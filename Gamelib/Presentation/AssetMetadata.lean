/-! Read PNG image and PCM WAVE metadata from supplied bytes. Inspect headers,
stream lengths and optional integer sample statistics. -/

namespace Gamelib.AssetMetadata

inductive Color where
  | grayscale | rgb | indexed | grayscaleAlpha | rgba
  deriving Repr, DecidableEq

structure Image where
  width : Nat
  height : Nat
  depth : Nat
  color : Color
  interlaced : Bool
  deriving Repr, DecidableEq

structure Sound where
  channels : Nat
  rate : Nat
  bits : Nat
  frames : Nat
  deriving Repr, DecidableEq

/-- Duration in seconds. The frame count includes all channels at each instant. -/
def Sound.seconds (s : Sound) : Rat := (s.frames : Rat) / s.rate

/-- Byte offsets count from the start of the supplied buffer. -/
inductive Fault where
  | truncated | signature | header | dimension | color | bitDepth | checksum
  | length | duplicate | encoding | channels | rate | blockSize | byteRate
  | missingFormat | missingData | partialFrame
  deriving Repr, DecidableEq

inductive Field where
  | width | height | depth | color | interlaced | channels | rate | bits | frames
  deriving Repr, DecidableEq

inductive Issue where
  | absent
  | malformed (offset : Nat) (fault : Fault)
  | mismatch (field : Field) (expected actual : Nat)
  deriving Repr, DecidableEq

private def byte (a : ByteArray) (i : Nat) := a[i]!.toNat
private def u16 (a : ByteArray) (i : Nat) := byte a i + 256 * byte a (i+1)
private def u32 (a : ByteArray) (i : Nat) := u16 a i + 65536 * u16 a (i+2)
private def big (a : ByteArray) (i : Nat) :=
  16777216*byte a i + 65536*byte a (i+1) + 256*byte a (i+2) + byte a (i+3)

private def tag (a : ByteArray) (i : Nat) (name : String) :=
  a.extract i (i+4) == name.toUTF8

private def crcTable : Array UInt32 := Id.run do
  let mut table := #[]
  for n in [:256] do
    let mut c := n.toUInt32
    for _ in [:8] do
      c := (c >>> 1) ^^^ (if c &&& 1 == 0 then 0 else 0xedb88320)
    table := table.push c
  return table

private def crc (a : ByteArray) (start stop : Nat) : UInt32 := Id.run do
  let mut c : UInt32 := 0xffffffff
  for i in [start:stop] do
    c := (c >>> 8) ^^^ crcTable[((c ^^^ a[i]!.toUInt32) &&& 255).toNat]!
  return c ^^^ 0xffffffff

/-- PNG color type codes as stored in IHDR. -/
def Color.code : Color → Nat
  | .grayscale => 0
  | .rgb => 2
  | .indexed => 3
  | .grayscaleAlpha => 4
  | .rgba => 6

/-- Read the 33-byte PNG signature and IHDR including its CRC. This accepts
a header alone. It does not establish that the image data can be decoded. -/
def png (a : ByteArray) : Except Issue Image := do
  if a.size < 33 then throw (.malformed a.size .truncated)
  if a.extract 0 8 != ByteArray.mk #[137,80,78,71,13,10,26,10] then
    throw (.malformed 0 .signature)
  if big a 8 != 13 || !tag a 12 "IHDR" then throw (.malformed 8 .header)
  let w := big a 16
  let h := big a 20
  if w == 0 || w > 0x7fffffff then throw (.malformed 16 .dimension)
  if h == 0 || h > 0x7fffffff then throw (.malformed 20 .dimension)
  let d := byte a 24
  let c : Color ← match byte a 25 with
    | 0 => pure .grayscale
    | 2 => pure .rgb
    | 3 => pure .indexed
    | 4 => pure .grayscaleAlpha
    | 6 => pure .rgba
    | _ => throw (.malformed 25 .color)
  let depths := match c with
    | .grayscale => [1,2,4,8,16]
    | .indexed => [1,2,4,8]
    | _ => [8,16]
  if !depths.contains d then throw (.malformed 24 .bitDepth)
  if byte a 26 != 0 then throw (.malformed 26 .encoding)
  if byte a 27 != 0 then throw (.malformed 27 .encoding)
  if byte a 28 > 1 then throw (.malformed 28 .encoding)
  if big a 29 != (crc a 12 29).toNat then throw (.malformed 29 .checksum)
  return ⟨w,h,d,c,byte a 28 == 1⟩

/-- Check critical PNG chunk order and all checksums. Require a palette for
indexed color, consecutive image data chunks and a final empty end chunk.
Check the position, length and count of gamma chunks. Skip other ancillary
chunk rules. This check does not decompress pixels. -/
def pngContainer (a : ByteArray) : Except Issue Image := do
  let image ← png a
  let mut pos := 33
  let mut gamma := false
  let mut palette := false
  let mut data := false
  let mut closed := false
  let mut payload := 0
  for _ in [:a.size/12+1] do
    if pos+12 > a.size then throw (.malformed pos .truncated)
    let n := big a pos
    let stop := pos+8+n
    if n > 0x7fffffff || stop+4 > a.size then throw (.malformed pos .length)
    let name := pos+4
    for j in [name:name+4] do
      let b := byte a j
      if !(65 ≤ b && b ≤ 90 || 97 ≤ b && b ≤ 122 && j != name+2) then
        throw (.malformed j .header)
    if (crc a name stop).toNat != big a stop then throw (.malformed stop .checksum)
    if tag a name "IDAT" then
      if closed || (image.color == .indexed && !palette) then throw (.malformed name .header)
      data := true
      payload := payload+n
    else
      if data then closed := true
      if tag a name "IEND" then
        if n != 0 || stop+4 != a.size then throw (.malformed pos .length)
        if payload == 0 then throw (.malformed name .missingData)
        return image
      else if tag a name "gAMA" then
        if gamma then throw (.malformed name .duplicate)
        if data || palette then throw (.malformed name .header)
        if n != 4 then throw (.malformed pos .length)
        if big a (pos+8) == 0 then throw (.malformed (pos+8) .encoding)
        gamma := true
      else if tag a name "PLTE" then
        if palette then throw (.malformed name .duplicate)
        if data || image.color == .grayscale || image.color == .grayscaleAlpha then
          throw (.malformed name .color)
        if n == 0 || n%3 != 0 || n > 768 || (image.color == .indexed && n/3 > 2^image.depth) then
          throw (.malformed pos .length)
        palette := true
      else if tag a name "IHDR" then throw (.malformed name .duplicate)
      else if byte a name < 97 then throw (.malformed name .encoding)
    pos := stop+4
  throw (.malformed pos .truncated)

private def format (a : ByteArray) (i n : Nat) (checkMask : Bool) : Except Issue Sound := do
  if n < 16 then throw (.malformed i .header)
  let codec := u16 a i
  let channels := u16 a (i+2)
  let rate := u32 a (i+4)
  let bits := u16 a (i+14)
  if channels == 0 then throw (.malformed (i+2) .channels)
  if rate == 0 then throw (.malformed (i+4) .rate)
  if ![8,16,24,32].contains bits then throw (.malformed (i+14) .bitDepth)
  if codec == 1 then
    if n != 16 && (n != 18 || u16 a (i+16) != 0) then throw (.malformed i .length)
  else if codec == 0xfffe then
    if n != 40 || u16 a (i+16) != 22 then throw (.malformed i .length)
    if u16 a (i+18) != bits then throw (.malformed (i+18) .bitDepth)
    if checkMask then
      let mask := u32 a (i+20)
      if mask != 0 && (List.range 32).countP mask.testBit != channels then
        throw (.malformed (i+20) .channels)
    if a.extract (i+24) (i+40) !=
        ByteArray.mk #[1,0,0,0,0,0,16,0,128,0,0,170,0,56,155,113] then
      throw (.malformed (i+24) .encoding)
  else throw (.malformed i .encoding)
  let block := channels * (bits/8)
  if u16 a (i+12) != block then throw (.malformed (i+12) .blockSize)
  if u32 a (i+8) != rate*block then throw (.malformed (i+8) .byteRate)
  return ⟨channels,rate,bits,0⟩

private def pcm (a : ByteArray) (checkMask := false) : Except Issue (Sound × Nat) := do
  if a.size < 12 then throw (.malformed a.size .truncated)
  if !tag a 0 "RIFF" then throw (.malformed 0 .signature)
  if !tag a 8 "WAVE" then throw (.malformed 8 .signature)
  if u32 a 4 + 8 != a.size then throw (.malformed 4 .length)
  let mut header : Option Sound := none
  let mut start := 0
  let mut i := 12
  for _ in [:a.size/8+1] do
    if i == a.size then break
    if i+8 > a.size then throw (.malformed i .truncated)
    let n := u32 a (i+4)
    let next := i+8+n+n%2
    if next > a.size then throw (.malformed (i+4) .length)
    if tag a i "fmt " then
      if header.isSome then throw (.malformed i .duplicate)
      header := some (← format a (i+8) n checkMask)
    else if tag a i "data" then
      if start != 0 then throw (.malformed i .duplicate)
      let some m := header | throw (.malformed i .missingFormat)
      let block := m.channels * (m.bits/8)
      if n%block != 0 then throw (.malformed (i+4) .partialFrame)
      header := some {m with frames := n/block}
      start := i+8
    i := next
  let some m := header | throw (.malformed i .missingFormat)
  if start == 0 then throw (.malformed i .missingData)
  return (m,start)

/-- Read a complete little-endian RIFF/WAVE container. Accept packed integer
PCM (8, 16, 24 or 32 bits) and extensible PCM with the same valid and
container bit depths. Require exactly one format chunk followed by one data
chunk. Skip other chunks, including their even-byte padding. -/
def wav (a : ByteArray) : Except Issue Sound := (pcm a).map Prod.fst

/-- Check the speaker count in extensible PCM. A zero mask leaves speakers
unassigned. Report the offset of a nonzero mask with the wrong bit count. -/
def wavCheckedMask (a : ByteArray) : Except Issue Sound := (pcm a true).map Prod.fst

/-- Statistics across all channels. Peak and mean square use full scale as
the unit. A rail sample equals the minimum or maximum representable value.
Rail counts alone cannot establish audible clipping. -/
structure Levels where
  sound : Sound
  peak : Rat
  meanSquare : Rat
  rails : Nat
  deriving Repr, DecidableEq

/-- Scan integer PCM once after validating the container. Center unsigned
8-bit samples at 128. Interpret wider samples as signed little-endian values.
An empty clip has zero peak, mean square and rail count. -/
def levels (a : ByteArray) : Except Issue Levels := do
  let (sound,start) ← pcm a
  let size := sound.bits / 8
  let scale : Nat := 2 ^ (sound.bits - 1)
  let count := sound.channels * sound.frames
  let mut peak : Nat := 0
  let mut squares : Nat := 0
  let mut rails := 0
  for i in [:count] do
    let pos := start + i*size
    let raw := match size with
      | 1 => (byte a pos + scale) % (2*scale)
      | 2 => u16 a pos
      | 3 => u16 a pos + 65536 * byte a (pos+2)
      | _ => u32 a pos
    let mag := if raw < scale then raw else 2*scale - raw
    peak := max peak mag
    squares := squares + mag*mag
    if raw == scale || raw+1 == scale then rails := rails+1
  return ⟨sound,(peak : Rat)/scale,
    if count == 0 then 0 else (squares : Rat)/(count*scale*scale : Nat),rails⟩

structure ImageSpec where
  width : Option Nat := none
  height : Option Nat := none
  depth : Option Nat := none
  color : Option Color := none
  interlaced : Option Bool := none
  deriving Repr, DecidableEq

structure SoundSpec where
  channels : Option Nat := none
  rate : Option Nat := none
  bits : Option Nat := none
  frames : Option Nat := none
  deriving Repr, DecidableEq

inductive Requirement where
  | png (spec : ImageSpec)
  | wav (spec : SoundSpec)
  deriving Repr, DecidableEq

private def compareFields (rows : List (Field × Option Nat × Nat)) : List Issue :=
  rows.filterMap fun (field,expected,actual) => do
    let n ← expected
    if n == actual then none else some (.mismatch field n actual)

/-- Report each specified mismatch in declaration order. Color uses the PNG
type code. Interlacing uses zero for false and one for true. -/
def ImageSpec.issues (s : ImageSpec) (m : Image) : List Issue :=
  compareFields [(.width,s.width,m.width),(.height,s.height,m.height),(.depth,s.depth,m.depth),
    (.color,s.color.map Color.code,m.color.code),
    (.interlaced,s.interlaced.map Bool.toNat,m.interlaced.toNat)]

def SoundSpec.issues (s : SoundSpec) (m : Sound) : List Issue :=
  compareFields [(.channels,s.channels,m.channels),(.rate,s.rate,m.rate),
    (.bits,s.bits,m.bits),(.frames,s.frames,m.frames)]

/-- Distinguish absent bytes, a failed parse and mismatched fields.
An empty list means the selected header checks passed. -/
def Requirement.audit (req : Requirement) (bytes : Option ByteArray) : List Issue :=
  match bytes with
  | none => [.absent]
  | some a =>
    match req with
    | .png s => match AssetMetadata.png a with
      | .error e => [e]
      | .ok m => s.issues m
    | .wav s => match AssetMetadata.wav a with
      | .error e => [e]
      | .ok m => s.issues m

/-- Preserve the input key, order and multiplicity of every failing row. -/
def audit {K : Type} (read : K → Option ByteArray) (rows : List (K × Requirement)) :=
  rows.flatMap fun (k,r) => (r.audit (read k)).map fun issue => (k,issue)

theorem mem_audit {K : Type} (read : K → Option ByteArray) (rows : List (K × Requirement))
    (k : K) (issue : Issue) :
    (k,issue) ∈ audit read rows ↔ ∃ r, (k,r) ∈ rows ∧ issue ∈ r.audit (read k) := by
  simp [audit,List.mem_flatMap]
  constructor
  · rintro ⟨_,r,h,bad,rfl⟩; exact ⟨r,h,bad⟩
  · rintro ⟨r,h,bad⟩; exact ⟨k,r,h,bad,rfl⟩

end Gamelib.AssetMetadata
