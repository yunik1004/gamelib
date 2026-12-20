import EvaluationTool.Media

/-! Test local clip analysis with synthetic PCM, GIF and video. -/

namespace Tests.Media
open EvaluationTool.Media System

private def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw <| IO.userError message

private def rejects (file : FilePath) (timeout : Nat := 10) (reason : String := "") : IO Unit := do
  try
    discard <| describe file timeout
  catch e =>
    check (e.toString.contains reason) s!"Unexpected rejection: {e}"
    return
  throw <| IO.userError s!"Expected rejection for {file}"

private def clip (dest : FilePath) (options : Array String) : IO Unit := do
  discard <| IO.Process.run {
    cmd := "ffmpeg"
    env := #[("LD_LIBRARY_PATH",none),("FFREPORT",none)]
    args := #["-nostdin","-loglevel","error","-threads","1","-filter_threads","1"] ++
      options ++ #[dest.toString] }

private def pcm (dir : FilePath) (bytes : ByteArray) (channels := 1) : IO String := do
  let raw := dir / "source.pcm"
  let path := dir / "input clip.wav"
  IO.FS.writeBinFile raw bytes
  clip path #["-y","-f","s16le","-ar","48000","-ac",toString channels,"-i",raw.toString]
  let (text,frames) ← describe path 10
  check frames.isEmpty "Audio produced images"
  return text

private def repeatBytes (pattern : Array UInt8) (n : Nat) : ByteArray := Id.run do
  let mut data := ByteArray.empty
  for _ in [:n] do
    for b in pattern do data := data.push b
  return data

private def levels : IO Unit := IO.FS.withTempDir fun dir => do
  let gap := ByteArray.mk (Array.replicate (960 * 20) 0)
  let tone := repeatBytes #[0,64,0,192] 2400
  let text ← pcm dir (gap ++ tone ++ gap.extract 0 (960 * 19) ++ tone ++ gap)
  check (text.contains "0.790 s decoded" && text.contains "RMS -11.99 dBFS" &&
    text.contains "Sample peak -6.02 dBFS" && text.endsWith "0.000-0.200, 0.590-0.790.") text
  let stereo ← pcm dir (repeatBytes #[0,0,103,0] 9600 ++ repeatBytes #[104,0,0,0] 9600) 2
  check (stereo.endsWith "0.000-0.200.") stereo
  let quiet ← pcm dir (ByteArray.mk (Array.replicate 24000 0))
  check (quiet == "Container duration: 0.250 s.\nAudio: 0.250 s decoded, 48 kHz, 1 channel(s), " ++
    "16-bit PCM. Track start: unknown s. RMS -inf dBFS. Sample peak -inf dBFS. " ++
    "Silence in seconds from audio start (10 ms blocks below -50 dBFS for at least 0.2 s): 0.000-0.250.") quiet

private def animation : IO Unit := IO.FS.withTempDir fun dir => do
  let path := dir / "input.gif"
  clip path #["-f","lavfi","-i","testsrc2=size=32x24:rate=10:duration=0.3",
    "-vf","setpts='if(eq(N,2),5,N)'","-fps_mode","passthrough"]
  let (text,frames) ← describe path 10
  check (frames.size == 3 && !text.contains "Audio:" &&
    text.contains "1 at 0.000000 s, 2 at 0.100000 s, 3 at 0.500000 s") text
  IO.FS.writeFile frames[0]! "keep"
  rejects path
  check ((← IO.FS.readFile frames[0]!) == "keep") "Replaced a sample"

private def movingBar : IO Unit := IO.FS.withTempDir fun dir => do
  let path := dir / "moving.gif"
  let source := dir / "bar.rgb"
  let mut pixels := ByteArray.empty
  for i in [:15] do
    let row := repeatBytes #[0,0,255] (i*2) ++ repeatBytes #[255,0,0] 4 ++
      repeatBytes #[0,0,255] (28-i*2)
    for _ in [:8] do pixels := pixels ++ row
  IO.FS.writeBinFile source pixels
  clip path #["-f","rawvideo","-pix_fmt","rgb24","-s","32x8","-framerate","10","-i",source.toString]
  let (text, frames) ← describe path 10
  check (frames.size == 8 && text.contains "Container duration: 1.500 s.") text
  let out := dir / "samples.rgb"
  clip out #["-start_number","1","-i",(dir / "sample-%02d.png").toString,
    "-pix_fmt","rgb24","-f","rawvideo"]
  let samples ← IO.FS.readBinFile out
  check (samples.size == 8 * 32 * 8 * 3) "Unexpected animation sample size"
  for i in [:8] do
    check (text.contains s!"{i+1} at {i/5}.{i%5*2}00000 s") text
    for x in [:32] do
      let red := samples[(i*32*8 + x)*3]! > 180
      check (decide red == (4*i <= x && x < 4*i + 4)) "Bar position does not match sample time"

private def movie : IO Unit := IO.FS.withTempDir fun dir => do
  let path := dir / "input.mp4"
  clip path #["-f","lavfi","-i","testsrc2=size=1280x320:rate=10:duration=1",
    "-f","lavfi","-i","sine=frequency=440:duration=1","-c:v","mpeg4","-c:a","aac"]
  let (text,frames) ← describe path 10
  check (frames.size == 8 && text.contains "Audio:" && text.contains "10 frames" &&
    text.contains "8 at 0.900000 s") text
  for i in [:frames.size] do
    let frame := frames[i]!
    check (frame == dir / s!"sample-0{i+1}.png") "Unexpected sample name"
    let bytes ← IO.FS.readBinFile frame
    check ((bytes.extract 0 8).data == #[137,80,78,71,13,10,26,10] &&
      (bytes.extract 16 24).data == #[0,0,3,192,0,0,0,240]) "Expected a 960 by 240 PNG"

private def limits : IO Unit := IO.FS.withTempDir fun dir => do
  let input := dir / "input.wav"
  clip input #["-f","lavfi","-i","anullsrc=duration=0.2"]
  rejects input 0 "positive timeout"
  let link := dir / "link.wav"
  discard <| IO.Process.run {cmd := "ln", args := #["-s",input.toString,link.toString]}
  rejects link 10 "supported local media file"
  let playlist := dir / "playlist.mp4"
  IO.FS.writeFile playlist "ffconcat version 1.0\nfile input.wav\n"
  rejects playlist 10 "ffprobe"
  discard <| IO.Process.run {cmd := "truncate", args := #["-s",toString (maxBytes+1),input.toString]}
  rejects input 10 "64 MiB"
  let long := dir / "long.wav"
  clip long #["-f","lavfi","-i","anullsrc=r=8000:cl=mono:duration=121"]
  rejects long 10 "duration"
  let fast := dir / "fast.mkv"
  clip fast #["-f","lavfi","-i","color=size=8x8:rate=125:duration=116","-c:v","ffv1"]
  rejects fast 10 "too many frames"
  check (!(← (dir / "sample-01.png").pathExists)) "Unexpected output after rejection"

def run : IO Unit := do
  check ([".wav",".flac",".mp3",".aac",".ogg",".opus",".gif",".mkv",".webm",".mp4",".mov",".m4a"].all
    supports && supports ".GIF" && !supports ".txt") "Wrong media extensions"
  levels
  animation
  movingBar
  movie
  limits

end Tests.Media
