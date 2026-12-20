import Lean.Data.Json

/-! Decode a bounded local clip and measure its first audio and video streams. -/

namespace EvaluationTool.Media
open Lean System

def maxBytes : Nat := 64 * 1024 * 1024
private def maxSeconds : Nat := 120
private def maxFrames : Nat := 14400
private def rate : Nat := 48000

private def format (suffix : String) : String :=
  match (suffix.toLower.dropPrefix ".").toString with
  | "wav" => "wav"
  | "aac" => "aac"
  | "mp3" => "mp3"
  | "flac" => "flac"
  | "ogg" | "opus" => "ogg"
  | "gif" => "gif"
  | "mkv" | "webm" => "matroska,webm"
  | "mov" | "mp4" | "m4a" => "mov,mp4,m4a,3gp,3g2,mj2"
  | _ => ""

def supports (suffix : String) : Bool := !(format suffix).isEmpty

private structure Input where
  path : FilePath
  demuxers : String
  deadline : Nat

private def remaining (input : Input) : IO Nat := do
  let ms := input.deadline - (← IO.monoMsNow)
  if ms == 0 then throw <| IO.userError "Media analysis timed out"
  return ms

-- The fixed shell command redirects a seekable file to stdin. Pass paths as arguments.
-- Allow only the fd protocol. Each child shares one deadline for the clip.
private def decode (input : Input) (tool : String) (options : Array String)
    (cwd : Option FilePath := none) : IO ByteArray := do
  let ms ← remaining input
  let args := #["-k", "1", s!"{ms / 1000}.{(toString (1000 + ms % 1000)).drop 1}",
    "prlimit", "--as=1073741824", "--fsize=8388608", "--",
    "sh", "-c", "exec \"$@\" < \"$0\"", input.path.toString, tool,
    "-loglevel", "error", "-max_alloc", "134217728", "-max_pixels", "8847360",
    "-max_streams", "16", "-threads", "1", "-protocol_whitelist", "fd",
    "-format_whitelist", input.demuxers]
  let extra := if tool == "ffmpeg" then #["-nostdin","-xerror","-filter_threads","1","-n"] else #[]
  let child ← IO.Process.spawn {
    cmd := "timeout", cwd, stdin := .null, stdout := .piped,
    stderr := .null, env := #[("FFREPORT",none),("LD_LIBRARY_PATH",none)],
    args := args ++ extra ++ #["-i","fd:"] ++ options}
  let bytes ← child.stdout.readBinToEnd
  let code ← child.wait
  if code == 124 || code == 137 then throw <| IO.userError "Media analysis timed out"
  if code != 0 then
    throw <| IO.userError s!"{tool} could not process the clip. Check the format, limits and fd: support."
  return bytes

private def utf8 (bytes : ByteArray) : IO String := do
  let some s := String.fromUTF8? bytes | throw <| IO.userError "Invalid media metadata"
  return s

private def number (text : String) : IO Float := do
  let n ← IO.ofExcept (Json.parse text >>= Json.getNum?)
  let x := n.toFloat
  unless x.isFinite do throw <| IO.userError "Invalid media timestamp"
  return x

-- Round the exact binary value to the nearest decimal, with ties to even.
private def fixed (x : Float) (places : Nat) : String := Id.run do
  let bits := x.abs.toBits.toNat
  let exp := bits / 2^52
  let mantissa := bits % 2^52 + if exp == 0 then 0 else 2^52
  let scale := 10^places
  let num := mantissa * scale * 2^(exp - 1075)
  let den := 2^(1075 - max 1 exp)
  let q := num / den
  let twice := 2 * (num % den)
  let n := if twice > den || (twice == den && q % 2 == 1) then q+1 else q
  let tail := (toString (scale + n % scale)).drop 1
  return (if x < 0 then "-" else "") ++ s!"{n / scale}.{tail}"

private def db (x : Float) :=
  if x == 0 then "-inf" else fixed (20 * (x / 32768).log10) 2

private def start (stream : Json) :=
  ((stream.getObjValD "start_time").getStr?).toOption.getD "unknown"

private def mapping (stream : Json) : IO (Array String) := do
  let index ← IO.ofExcept ((stream.getObjValD "index").getNat?)
  return #["-map",s!"0:{index}"]

private def audio (input : Input) (stream : Json) : IO String := do
  let channels := min 2 (← IO.ofExcept (stream.getObjValD "channels").getNat?)
  if channels == 0 then throw <| IO.userError "Unknown audio channel count"
  let limit := rate * maxSeconds
  let raw ← decode input "ffmpeg" ((← mapping stream) ++ #["-ac", toString channels,
    "-af", s!"aresample={rate},atrim=end_sample={limit+1}", "-f", "s16le", "-"])
  let count := raw.size / 2
  if count == 0 || count > limit * channels then
    throw <| IO.userError "Empty audio or decoded duration exceeds the limit"
  let scale := rate * channels
  let width := scale / 100
  let seconds := fun (i : Nat) => fixed (i.toFloat / scale.toFloat) 3
  let mut sum := 0
  let mut peak := 0
  let mut quiet := 0
  let mut windows := #[]
  for b in [:(count + width - 1) / width] do
    let i := b * width
    let mut level := 0
    let stop := min (i + width) count
    for j in [i:stop] do
      let code := raw[2*j]!.toNat + 256 * raw[2*j+1]!.toNat
      let sample := min code (65536-code)
      sum := sum + sample * sample
      level := max level sample
    peak := max peak level
    -- 103 is the largest signed 16-bit magnitude below -50 dBFS.
    if level > 103 then
      if i - quiet >= width * 20 then windows := windows.push s!"{seconds quiet}-{seconds i}"
      quiet := stop
  if count - quiet >= width * 20 then windows := windows.push s!"{seconds quiet}-{seconds count}"
  let spans := if windows.isEmpty then "none" else String.intercalate ", " windows.toList
  let rms := (sum.toFloat / count.toFloat).sqrt
  return s!"Audio: {seconds count} s decoded, 48 kHz, {channels} channel(s), 16-bit PCM. " ++
    s!"Track start: {start stream} s. RMS {db rms} dBFS. Sample peak {db peak.toFloat} dBFS. " ++
    s!"Silence in seconds from audio start (10 ms blocks below -50 dBFS for at least 0.2 s): {spans}."

private def sampleIndices (times : Array Float) : Array Nat := Id.run do
  if times.size <= 8 then return Array.range times.size
  let mut indices := #[0]
  for n in [1:7] do
    let target := times[0]! + (times.back! - times[0]!) * n.toFloat / 7
    let mut best := 0
    for i in [1:times.size] do
      if (times[i]! - target).abs < (times[best]! - target).abs then best := i
    if best != indices.back! then indices := indices.push best
  if indices.back! != times.size - 1 then indices := indices.push (times.size - 1)
  return indices

private def video (input : Input) (stream : Json) (path : FilePath) :
    IO (String × Array FilePath) := do
  let map ← mapping stream
  let metadata := "setpts=PTS-STARTPTS,metadata=mode=add:key=sample:value=1," ++
    "metadata=mode=print:key=sample:file=-"
  let text ← utf8 (← decode input "ffmpeg" (map ++ #["-vf",metadata,"-fps_mode","passthrough",
    "-frames:v",toString (maxFrames+1),"-f","null","-"]))
  let mut times := #[]
  for line in text.splitOn "\n" do
    if let [_, stamp] := line.splitOn "pts_time:" then
      let t ← number stamp.trimAscii.toString
      if t < times.back?.getD 0 || t > maxSeconds.toFloat then
        throw <| IO.userError "Invalid or excessive video duration"
      times := times.push t
  if times.isEmpty || times.size > maxFrames then
    throw <| IO.userError "Missing video timestamps or too many frames"
  let indices := sampleIndices times
  let select := String.intercalate "+" (indices.toList.map fun i => s!"eq(n,{i})")
  let filters := s!"select='{select}',scale='min(960,iw)':'min(960,ih)':force_original_aspect_ratio=decrease"
  let mut labels := #[]
  let mut frames := #[]
  for i in [:indices.size] do
    labels := labels.push s!"{i+1} at {fixed times[indices[i]!]! 6} s"
    frames := frames.push (path.withFileName s!"sample-0{i+1}.png")
  IO.FS.withTempDir fun tmp => do
    let _ ← decode input "ffmpeg" (map ++ #["-vf",filters,"-fps_mode","passthrough",
      "-frames:v",toString indices.size,"-threads","1","sample-%02d.png"]) (some tmp)
    for frame in frames do
      let bytes ← IO.FS.readBinFile (tmp / frame.fileName.get!)
      IO.FS.withFile frame .writeNew fun handle => handle.write bytes
  let summary := s!"Video: {times.size} frames. Track start: {start stream} s. " ++
    "Attached samples relative to video start: " ++ String.intercalate ", " labels.toList ++ "."
  return (summary, frames)

/-- Use the first video and audio streams. Write PNG samples beside the input. -/
def describe (path : FilePath) (timeout : Nat) : IO (String × Array FilePath) := do
  let demuxers := format (path.extension.getD "")
  let stat ← path.symlinkMetadata
  if demuxers.isEmpty || stat.type != .file then
    throw <| IO.userError "Expected a supported local media file"
  if timeout == 0 || stat.byteSize == 0 || stat.byteSize.toNat > maxBytes then
    throw <| IO.userError "Use a positive timeout and a nonempty clip up to 64 MiB"
  let input := Input.mk (← IO.FS.realPath path) demuxers ((← IO.monoMsNow) + timeout * 1000)
  let info ← utf8 (← decode input "ffprobe" #["-show_entries",
    "stream=index,codec_type,channels,start_time:stream_disposition=attached_pic:format=duration",
    "-of","json"])
  let probe ← IO.ofExcept (Json.parse info)
  let duration ← number (← IO.ofExcept (((probe.getObjValD "format").getObjValD "duration").getStr?))
  unless 0 < duration && duration <= maxSeconds.toFloat do
    throw <| IO.userError "Expected a known duration of up to 120 seconds"
  let streams ← IO.ofExcept (probe.getObjValD "streams").getArr?
  let sound := streams.find? fun s => s.getObjValD "codec_type" == toJson "audio"
  let movie := streams.find? fun s => s.getObjValD "codec_type" == toJson "video" &&
    (s.getObjValD "disposition").getObjValD "attached_pic" == toJson 0
  if sound.isNone && movie.isNone then throw <| IO.userError "No video or audio track"
  let mut summary := s!"Container duration: {fixed duration 3} s."
  if let some s := sound then
    summary := summary ++ "\n" ++ (← audio input s)
    discard <| remaining input
  if let some s := movie then
    let (details, frames) ← video input s path
    return (summary ++ "\n" ++ details, frames)
  return (summary, #[])

end EvaluationTool.Media
