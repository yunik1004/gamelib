import Gamelib.World.Show.Cue

/-! Checks for captions. A caption is a cue on the channel `caption` whose asset is a key of the texts. The checks compare the cues of a run with a reader: is there time to read, are there too many at
once, and does each important sound have a caption.

Limits: the reading speed is an estimate for adults, so give slow readers a setting for longer captions. The checks see the runs that you give. -/

namespace Gamelib.World.Show

/-- What a reader can do. `speed` is in letters per second. A letter of Chinese, Japanese or Korean counts `dense` times. `least` is the shortest time in seconds and `most` the number of captions at
once. -/
structure Reader where
  speed : Float := 17
  dense : Float := 2
  least : Float := 1
  most : Nat := 2
  deriving Repr, BEq, Inhabited

/-- The seconds that a text needs. -/
def Reader.needs (r : Reader) (text : String) : Float :=
  let n := text.toList.foldl (fun (n : Float) c => n + if 0x1100 ≤ c.val && c.val ≤ 0xFFDC then r.dense else 1) 0
  max r.least (n/r.speed)

/-- How long each cue of a channel really stood: until its end, or until another cue took its place. A cue that stands at the end of the run is left out. -/
def stood (shown : Array Cues) (times : Array Float) (channel : String := "caption") : List (Cue × Float) := Id.run do
  let same (a b : Cue) : Bool := a.serial == b.serial
  let mut live : List (Cue × Float) := []
  let mut out := []
  for (c,t) in shown.zip times do
    for x in c.ends do
      if x.channel == channel then
        if let some (y,t0) := live.find? fun (y,_) => same x y then
          out := (y,t - t0) :: out
          live := live.filter fun (y,_) => !same x y
    for x in c.begins do if x.channel == channel then live := (x,t) :: live
  return out.reverse

/-- Captions that go before somebody can read them, with the start and the seconds that are missing. `say` gives the text of a cue in the language of the player. -/
def hasty (reel : Array World) (shown : Array Cues) (say : Cue → String) (reader : Reader := {}) : List (String × Float × Float) :=
  (stood shown (reel.map (·.time))).filterMap fun (c,long) =>
    let lacks := reader.needs (say c) - long
    if lacks < 1e-3 then none else some (c.asset,c.start,lacks)

/-- The times at which more captions stand than the reader can follow. Only the start of each crowd counts. -/
def crowds (reel : Array World) (shown : Array Cues) (reader : Reader := {}) : List Float := Id.run do
  let mut out := []
  let mut on := false
  for (w,c) in reel.zip shown do
    let full := reader.most < c.plays.countP (·.channel == "caption")
    if full && !on then out := w.time :: out
    on := full
  return out.reverse

/-- Sounds without a caption that begins within `near` seconds and belongs to the same body, for players who do not hear. `counts` chooses the sounds that matter. The answer names each asset once. -/
def silent (shown : Array Cues) (counts : Cue → Bool := fun c => 1 < c.priority) (near : Float := 0.5) : List String :=
  let all := (shown.flatMap (·.begins)).toList
  let notes := all.filter (·.channel == "caption")
  (all.filterMap fun c => if c.channel != "sound" || !counts c || notes.any (fun n => (n.start - c.start).abs ≤ near && n.who == c.who) then none else some c.asset).eraseDups

/-- Better times for the captions of a run. Each one stands as long as the reader needs, at most `most` stand at once, and a caption waits until the one before it is read. It stays until its old end
if no other one needs the place. The result gives the cue, the start and the stop. The wait is the new start less the old one, so a long wait means too many words. -/
def retimed (shown : Array Cues) (say : Cue → String) (reader : Reader := {}) : List (Cue × Float × Float) := Id.run do
  let all := (((shown.flatMap (·.begins)).filter (·.channel == "caption")).toList).mergeSort fun a b => a.start ≤ b.start
  -- Each place holds its captions, the newest first.
  let mut places : List (List (Cue × Float × Float)) := List.replicate (max 1 reader.most) []
  for c in all do
    let free (l : List (Cue × Float × Float)) : Float := (l.head?.map (·.2.2)).getD 0
    let k := (places.zipIdx.foldl (init := (0,1e18)) fun (m : Nat × Float) (l,i) => if free l < m.2 then (i,free l) else m).1
    places := places.modify k fun l => let start := max c.start (free l); (c,start,start + reader.needs (say c)) :: l
  let held := places.flatMap fun l => (l.foldl (init := (([] : List (Cue × Float × Float)),1e18)) fun (out,next) (c,start,stop) =>
    ((c,start,max stop (min next ((c.stop).getD stop))) :: out,start)).1
  return held.mergeSort fun a b => a.2.1 ≤ b.2.1

end Gamelib.World.Show
