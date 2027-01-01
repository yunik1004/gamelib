import Gamelib.World.Show.Watch

/-! Music that follows the game: which tune plays, when it may change, how the two fade, and which layers sound. The result is a list of tunes with a place in the tune and a volume. Any engine can
play it.

The first row whose state holds gives the tune. A change waits for the next beat or bar of the tune that plays, so the music does not stumble. Two tunes fade with equal power.

Limits: a tune has one tempo. The volume is a factor for the amplitude from 0 to 1. -/

namespace Gamelib.World.Show

/-- When a tune may begin. -/
inductive Cut where | now | beat | bar deriving Repr, BEq, DecidableEq, Inhabited

/-- One row of the music.
* The tune plays while `on` holds for the listener. Put the most urgent row first and one that always holds last.
* `bpm` and `beats` give the bars. After `long` seconds the tune goes back to `back`. Without `long` it never does.
* `cut` says when it may replace another tune, and `fade` how long both sound.
* `least` is the shortest time in seconds that it plays, so that a short fight does not chop the music. `resumes` goes on at the old place.
* `layers` are more tracks of the same length with their own states, for example drums for danger. They need `fade` seconds to come and go. -/
structure Tune where
  name : String
  on : State
  bpm : Float := 120
  beats : Nat := 4
  long : Float := 0
  back : Float := 0
  cut : Cut := .bar
  fade : Float := 0.5
  least : Float := 0
  resumes : Bool := false
  layers : List (String × State) := []
  deriving Repr, Inhabited

/-- One track that sounds now: its name, its place in seconds and its volume. -/
structure Sounding where
  name : String
  place : Float
  volume : Float
  deriving Repr, BEq, Inhabited

/-- What the view remembers: the tunes with their place, their age, their part from 0 to 1 and the parts of their layers. The first one is the tune of now. -/
structure Band where
  plays : List (Nat × Float × Float × Float × List Float) := []
  places : List (Nat × Float) := []
  deriving Repr, Inhabited

/-- The seconds from a place to the next cut. Zero on a cut. -/
def Tune.wait (t : Tune) (cut : Cut) (place : Float) : Float :=
  let step := 60/max 1 t.bpm*(if cut == .bar then (max 1 t.beats).toFloat else 1)
  if cut == .now then 0 else let r := place - (place/step).floor*step; if r < 1e-6 || step - r < 1e-6 then 0 else step - r

private def Tune.next (t : Tune) (place dt : Float) : Float :=
  let p := place + dt
  if 0 < t.long && t.long ≤ p then t.back + (p - t.long) else p

private def toward (x goal step : Float) : Float := if x < goal then min goal (x + step) else max goal (x - step)

/-- The music for one listener. -/
def music (table : List Tune) (who : Id) : View Band (List Sounding) :=
  ⟨fun _ => {},fun w b => Id.run do
    let dt := w.tick
    let some t := w.thing? who | return ([],b)
    let want := table.findIdx? (·.on.holds w who t)
    let tune (k : Nat) : Tune := table.getD k default
    let part (x : State) : Float := if x.holds w who t then 1 else 0
    let mut b := b
    let mut new := false
    match b.plays with
    | [] => if let some k := want then
        b := {b with plays := [(k,0,0,1,(tune k).layers.map (part ·.2))]}
        new := true
    | (k,place,age,_) :: _ =>
      if want != some k && (tune k).least ≤ age then
        let cut := match want with | some n => (tune n).cut | none => .now
        -- Change in the tick that holds the cut.
        if (tune k).wait cut place < dt - 1e-9 then
          b := {b with places := (k,place) :: b.places.filter (·.1 != k)}
          if let some n := want then
            let old := b.plays.find? (·.1 == n)
            let from_ := match old with | some (_,p,_) => p | none => if (tune n).resumes then (b.places.lookup n).getD 0 else 0
            let share := (old.map (·.2.2.2.1)).getD (if (tune n).fade ≤ 0 then 1 else 0)
            b := {b with plays := (n,from_,0,share,(tune n).layers.map (part ·.2)) :: b.plays.filter (·.1 != n)}
            new := true
          else b := {b with plays := (table.length,0,0,0,[]) :: b.plays}
    let fade := (b.plays.head?.map fun (k,_) => (tune k).fade).getD 0
    let move (i : Nat) (x : Nat × Float × Float × Float × List Float) : Nat × Float × Float × Float × List Float :=
      let (k,place,age,share,layers) := x
      let u := tune k
      let step := if fade ≤ 0 then 1 else dt/fade
      let fresh := new && i == 0
      (k,if fresh then place else u.next place dt,if fresh then 0 else age + dt,toward share (if i == 0 then 1 else 0) step,
        (layers.zip u.layers).map fun (x,l) => toward x (part l.2) (if u.fade ≤ 0 then 1 else dt/u.fade))
    let plays := (b.plays.zipIdx.map fun (x,i) => move i x).zipIdx.filterMap fun (x,i) => if i == 0 || 0 < x.2.2.2.1 then some x else none
    let sounds := plays.flatMap fun (k,place,_,share,layers) => if table.length ≤ k then [] else
      let v := (share*1.5707963267948966).sin
      {name := (tune k).name,place,volume := v} :: (layers.zip (tune k).layers).filterMap fun (x,l) => if x ≤ 0 then none else some {name := l.1,place,volume := v*x}
    return (sounds,{b with plays})⟩

/-- The changes of the tune in a run, with the time in seconds of each. Many changes in a short time need a longer `least`. -/
def changes (table : List Tune) (reel : Array World) (heard : Array (List Sounding)) : List (Float × String) :=
  let name (l : List Sounding) : String := ((l.find? fun s => table.any (·.name == s.name)).map (·.name)).getD ""
  (List.range (heard.size - 1)).filterMap fun k =>
    let (a,b) := (name (heard.getD k []),name (heard.getD (k + 1) []))
    if a == b then none else some ((reel.getD (k + 1) {}).time,b)

end Gamelib.World.Show
