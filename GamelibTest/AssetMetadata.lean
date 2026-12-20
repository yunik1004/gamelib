import Gamelib.Presentation.AssetMetadata

namespace GamelibTest.AssetMetadata
open Gamelib.AssetMetadata

private def signature := ByteArray.mk #[137,80,78,71,13,10,26,10,0,0,0,13]
private def icon := signature ++ ByteArray.mk
  #[73,72,68,82,0,0,0,2,0,0,0,3,8,6,0,0,0,185,234,222,129]
private def indexed := signature ++ ByteArray.mk
  #[73,72,68,82,0,0,1,64,0,0,0,160,4,3,0,0,1,248,138,152,57]
private def sprite : Requirement :=
  .png {width := some 2,height := some 3,depth := some 8,color := some .rgba, interlaced := some false}

#guard (png icon).toOption == some ⟨2,3,8,.rgba,false⟩
#guard sprite.audit (some icon) == []
#guard sprite.audit none == [.absent]
#guard sprite.audit (some ByteArray.empty) == [.malformed 0 .truncated]
#guard sprite.audit (some indexed) ==
  [.mismatch .width 2 320,.mismatch .height 3 160,.mismatch .depth 8 4,
   .mismatch .color 6 3,.mismatch .interlaced 0 1]
#guard sprite.audit (some (icon.set! 0 1)) == [.malformed 0 .signature]
#guard sprite.audit (some (icon.set! 11 14)) == [.malformed 8 .header]
#guard sprite.audit (some (icon.set! 19 0)) == [.malformed 16 .dimension]
#guard sprite.audit (some (icon.set! 20 128)) == [.malformed 20 .dimension]
#guard sprite.audit (some (icon.set! 24 4)) == [.malformed 24 .bitDepth]
#guard sprite.audit (some (icon.set! 25 5)) == [.malformed 25 .color]
#guard sprite.audit (some (icon.set! 28 2)) == [.malformed 28 .encoding]
#guard sprite.audit (some (icon.set! 32 0)) == [.malformed 29 .checksum]
#guard (List.range icon.size).all fun i => (png (icon.extract 0 i)).toOption.isNone

-- Small RIFF fixtures use one byte for the sizes and zero the upper bytes.
private def word (n : Nat) := ByteArray.mk #[n.toUInt8,0,0,0]
private def chunk (name : String) (data : ByteArray) :=
  let padded := if data.size % 2 == 1 then data.push 0 else data
  name.toUTF8 ++ word data.size ++ padded
private def riff (body : ByteArray) :=
  "RIFF".toUTF8 ++ word (body.size+4) ++ "WAVE".toUTF8 ++ body
private def stereo := ByteArray.mk #[1,0,2,0,128,187,0,0,0,238,2,0,4,0,16,0]
private def fmt := chunk "fmt " stereo
private def data := chunk "data" (ByteArray.mk #[0,0,0,0,1,0,2,0])
private def clip := riff (fmt ++ data)
private def sound : Requirement :=
  .wav {channels := some 2,rate := some 48000,bits := some 16,frames := some 2}

#guard sound.audit (some clip) == []
#guard (wav clip).toOption.map Sound.seconds == some (1/24000)
#guard sound.audit (some (riff (chunk "JUNK" (ByteArray.mk #[7]) ++ fmt ++ data))) == []
#guard sound.audit (some (riff (fmt ++ chunk "data" ByteArray.empty))) == [.mismatch .frames 2 0]
#guard sound.audit (some (riff (fmt ++ fmt ++ data))) == [.malformed 36 .duplicate]
#guard sound.audit (some (riff (fmt ++ data ++ data))) == [.malformed 52 .duplicate]
#guard sound.audit (some (riff data)) == [.malformed 12 .missingFormat]
#guard sound.audit (some (riff fmt)) == [.malformed 36 .missingData]
#guard sound.audit (some (riff (fmt ++ chunk "data" (ByteArray.mk #[0])))) ==
  [.malformed 40 .partialFrame]
#guard sound.audit (some (clip.set! 4 255)) == [.malformed 4 .length]
#guard sound.audit (some (clip.set! 40 255)) == [.malformed 40 .length]
#guard sound.audit (some (clip.set! 20 3)) == [.malformed 20 .encoding]
#guard sound.audit (some (clip.set! 22 0)) == [.malformed 22 .channels]
#guard sound.audit (some (clip.set! 28 1)) == [.malformed 28 .byteRate]
#guard sound.audit (some (clip.set! 32 3)) == [.malformed 32 .blockSize]
#guard sound.audit (some (clip.set! 34 9)) == [.malformed 34 .bitDepth]
#guard (List.range clip.size).all fun i => (wav (clip.extract 0 i)).toOption.isNone

private def extended := ((stereo.set! 0 254).set! 1 255) ++ ByteArray.mk
  #[22,0,16,0,3,0,0,0,1,0,0,0,0,0,16,0,128,0,0,170,0,56,155,113]
#guard sound.audit (some (riff (chunk "fmt " extended ++ data))) == []
private def masked (mask : UInt8) := riff (chunk "fmt " (extended.set! 20 mask) ++ data)
#guard (wavCheckedMask (masked 0)).isOk
#guard (wavCheckedMask (masked 3)).isOk
#guard (wav (masked 7)).isOk
#guard match wavCheckedMask (masked 7) with
  | .error (.malformed 40 .channels) => true
  | _ => false
#guard sound.audit (some (riff (chunk "fmt " (extended.set! 24 3) ++ data))) ==
  [.malformed 44 .encoding]
private def mono := riff (chunk "fmt " (ByteArray.mk #[1,0,1,0,64,31,0,0,64,31,0,0,1,0,8,0])
  ++ chunk "data" (ByteArray.mk #[0,127,255]))
#guard sound.audit (some mono) == [.mismatch .channels 2 1,.mismatch .rate 48000 8000,
  .mismatch .bits 16 8,.mismatch .frames 2 3]
#guard audit (fun k => if k == 1 then some icon else none)
    [(0,sound),(1,sprite),(1,sound),(0,sprite)] ==
  [(0,.absent),(1,.malformed 0 .signature),(0,.absent)]

private def checkLevels (bits : Nat) (bytes : Array UInt8) :=
  let n := bits / 8
  let format := ByteArray.mk #[1,0,1,0,1,0,0,0,n.toUInt8,0,0,0,n.toUInt8,0,bits.toUInt8,0]
  let file := riff (chunk "fmt " format ++ chunk "JUNK" (.mk #[0]) ++ chunk "data" (.mk bytes))
  (levels file).toOption.map fun l => (l.peak,l.meanSquare,l.rails)

#guard checkLevels 8 #[] == some (0,0,0)
#guard checkLevels 8 #[128,128,128] == some (0,0,0)
#guard checkLevels 8 #[0,128,255] == some (1,32513/49152,2)
#guard checkLevels 16 #[0,128,0,64] == some (1,5/8,1)
#guard checkLevels 24 #[0,0,192] == some (1/2,1/4,0)
#guard checkLevels 32 #[0,0,0,128] == some (1,1,1)
#guard checkLevels 16 #[0] == none
#guard (levels clip).toOption.map (·.meanSquare) == some (5 / (4*32768*32768))
#guard (levels (clip.set! 4 255)).toOption.isNone

private def imageData := ByteArray.mk #[0,0,0,11,73,68,65,84,120,156,99,96,192,9,0,0,27,0,1,202,60,74,13]
private def finish := ByteArray.mk #[0,0,0,0,73,69,78,68,174,66,96,130]
private def palette := ByteArray.mk #[0,0,0,3,80,76,84,69,0,0,0,167,122,61,218]
private def note := ByteArray.mk #[0,0,0,6,116,69,88,116,120,0,105,110,102,111,27,117,118,112]
private def gamma := ByteArray.mk #[0,0,0,4,103,65,77,65,0,0,177,143,11,252,97,5]
private def image := icon ++ imageData ++ finish
#guard (pngContainer image).toOption == (png icon).toOption
#guard (pngContainer icon) matches .error (.malformed 33 .truncated)
#guard (pngContainer (icon ++ finish)) matches .error (.malformed 37 .missingData)
#guard (pngContainer (image.set! 41 0)) matches .error (.malformed _ .checksum)
#guard (pngContainer (image.push 0)) matches .error (.malformed _ .length)
#guard (pngContainer (indexed ++ imageData ++ finish)) matches .error (.malformed _ .header)
#guard (pngContainer (indexed ++ palette ++ imageData ++ finish)).toOption.isSome
#guard (pngContainer (icon ++ imageData ++ note ++ imageData ++ finish)).toOption.isNone
#guard (List.range image.size).all fun n => (pngContainer (image.extract 0 n)).toOption.isNone

#guard (pngContainer (icon ++ gamma ++ imageData ++ finish)).toOption.isSome
#guard pngContainer (icon ++ gamma ++ gamma ++ imageData ++ finish) matches .error (.malformed _ .duplicate)
#guard pngContainer (icon ++ imageData ++ gamma ++ finish) matches .error (.malformed _ .header)

end GamelibTest.AssetMetadata
