import Gamelib.Interaction.LaneChart.Rating
import Gamelib.World.Show.Tune

/-! Write charts of calls with the beats of a song, and check them for one body.

`LaneChart` stays the tool for lanes on a screen: the song and its tempo, the finger plan, the patterns, the rating and the preview. `lanes` turns such a chart into calls, so the same notes are
checked as lanes and played in the world. `written` does the same for bars with any calls, for example strikes and ducks.

The checks read the limbs of the body: their reach, speed and push. `tried` lets a player without errors play the whole chart, so it also finds what single checks miss, such as an arm that gets tired.

Limits: nothing here hears the music. The loads are estimates, so compare them with real players. -/

namespace Gamelib.World.Show
open Blockout (Vec)

/-- One call in a bar: the beat from the start of the bar, and the length in beats. -/
structure Beat where
  beat : Rat
  ask : Ask
  long : Rat := 0
  deriving Repr, BEq, Inhabited

private def sorted (name : String) (l : List Call) : Chart := ⟨name,(l.mergeSort fun a b => a.time ≤ b.time).toArray⟩

/-- Put bars into the sections of a song. `parts` holds one list of bars for each section. A short list starts again until the section is full. Later tempos count. -/
def written (s : LaneChart.Song) (parts : List (List (List Beat))) : Chart :=
  let at_ (b : Rat) : Float := (s.due b).real/1000
  sorted s.name <| (s.starts.zip parts).flatMap fun ((x,start),bars) =>
    (List.range (x.beats/max 1 s.bar)).flatMap fun k => ((bars[k % max 1 bars.length]?).getD []).map fun b =>
      let from_ : Rat := ((start + k*s.bar : Nat) : Rat) + b.beat
      {time := at_ from_,ask := b.ask,long := at_ (from_ + b.long) - at_ from_}

/-- A chart of lanes as calls. The order `tap` has the number of the lane in `what`, and a held note asks for it until its end. A slide asks for one lane after the other. A flick asks for the order
`flick` at the end of its note. -/
def lanes (c : LaneChart.Chart) (tap : String := "tap") (flick : String := "flick") : Chart :=
  let at_ (t : Nat) : Float := t.real/1000
  sorted s!"{c.song.name} {c.name}" <| c.hits.flatMap fun h =>
    let knots := (h.start,h.lane) :: h.path
    let held := (knots.zip h.path).map fun ((t,l),(u,_)) => ({time := at_ t,ask := .order tap (toString l) true,long := at_ (u - t)} : Call)
    let last := ((h.path.getLast?).map (·.2)).getD h.lane
    held ++ if h.flick then [{time := at_ h.stop,ask := .order flick (toString last)}] else if h.path.isEmpty then [{time := at_ h.start,ask := .order tap (toString h.lane)}] else []

/-! ## Checks for one body -/

private def spot? (c : Call) : Option (String × Vec × Float) := match c.ask with
  | .strike n q _ r _ | .stay n q r _ => some (n,q,r)
  | _ => none

private def strikes? (c : Call) : Bool := c.ask matches .strike ..

/-- The limb gets to the place of the call, with its tool for a strike. -/
private def reaches (w : World) (t limb : Thing) (c : Call) : Bool := match spot? c with
  | none => true
  | some (_,q,r) =>
    let p := t.at_ + t.frame.dir (q - if strikes? c then ⟨tool limb,0,0⟩ else {})
    (reachable t limb p (w.up t.at_) - p).length ≤ r

/-- Calls that the limbs of this body cannot reach, or for which it has no limb. -/
def beyond (w : World) (who : Id) (c : Chart) : List Nat := match w.thing? who with
  | none => []
  | some t => c.calls.toList.zipIdx.filterMap fun (x,k) => match x.limb? with
    | none => none
    | some n => if ((limb? w who n).any fun (_,h) => reaches w t h x) then none else some k

/-- Pairs of calls within `pair` seconds for which two limbs must cross by more than `cross` meters or come nearer than `apart`. -/
def crossed (w : World) (who : Id) (c : Chart) (pair : Float := 0.15) (cross : Float := 0.12) (apart : Float := 0.13) : List (Nat × Nat) := Id.run do
  let mut out := []
  for i in [0:c.calls.size] do
    let x := c.calls.getD i default
    let some (n,p,_) := spot? x | continue
    for j in [i+1:c.calls.size] do
      let y := c.calls.getD j default
      if x.time + x.long + pair < y.time then break
      let some (m,q,_) := spot? y | continue
      if n == m then continue
      let (some (_,a),some (_,b)) := (limb? w who n,limb? w who m) | continue
      let (u,v) := (a.base "joint y",b.base "joint y")
      -- A limb in the middle, such as the head, has no side.
      let wrong := 0.01 < u.abs && 0.01 < v.abs && u*v < 0 && cross < (if u < v then p.y - q.y else q.y - p.y)
      if wrong || (p - q).length < apart then out := (i,j) :: out
  return out.reverse

/-- Calls for which one order can count twice: the same verb and text within two times the widest window, in seconds. -/
def doubtful (c : Chart) (window : Float) : List (Nat × Nat) := Id.run do
  let mut out := []
  for i in [0:c.calls.size] do
    let x := c.calls.getD i default
    for j in [i+1:c.calls.size] do
      let y := c.calls.getD j default
      if x.time + 2*window < y.time then break
      match x.ask,y.ask with
      | .order a b _,.order p q _ => if a == p && (b == q || b == "" || q == "") then out := (i,j) :: out
      | _,_ => pure ()
  return out.reverse

/-- The load of each call with its time in milliseconds: 10 for an order, and for a limb up to 90 more by the part of its time that the way needs. Give it to `LaneChart.climbOf` for a difficulty, to
`LaneChart.peak` for the hardest moment and to `LaneChart.calm` for the rests, and compare the charts with `LaneChart.Scale`. -/
def loads (w : World) (who : Id) (c : Chart) : List (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut last : List (String × Vec × Float) := []
  for x in c.calls do
    let at_ := (1000*x.time).round.toUInt64.toNat
    let some (n,q,_) := spot? x | out := out.push (at_,10); continue
    let more : Float := match last.lookup n,limb? w who n with
      | some (p,t),some (_,h) => 90*min 1 (travel h (q - p).length/max 1e-3 (x.time - t))
      | _,_ => 0
    last := (n,q,x.time + x.long) :: last.filter (·.1 != n)
    out := out.push (at_,10 + more.round.toUInt64.toNat)
  return out.toList

/-- The chart for the body `to`, written for the body `from_`. Each place keeps its direction from the joint, and its distance changes with the length of the limb. -/
def fitted (w : World) (from_ to : Id) (c : Chart) : Chart := {c with calls := c.calls.map fun x =>
  let move (n : String) (q : Vec) : Vec := match limb? w from_ n,limb? w to n with
    | some (_,a),some (_,b) =>
      let joint (h : Thing) : Vec := ⟨h.base "joint x",h.base "joint y",h.base "joint z"⟩
      joint b + (q - joint a).scale (b.base "joint long" 0.7/max 0.01 (a.base "joint long" 0.7))
    | _,_ => q
  {x with ask := match x.ask with
    | .strike n q way r s => .strike n (move n q) way r s
    | .stay n q r part => .stay n (move n q) r part
    | a => a}}

/-- The chart for a body that cannot do all of it. Another limb takes the calls of a limb that the body does not have, on its own side and nearer to the middle by `squeeze`. Calls out of reach, and
calls that come too soon after the last one of the same limb, fall out. -/
def suited (w : World) (who : Id) (c : Chart) (squeeze : Float := 0.5) : Chart := Id.run do
  let some t := w.thing? who | return c
  let arms := w.things.toList.filter fun h => !h.gone && h.ties.any (fun (j,a,_) => j == who && a == "limb") && 0.01 < (h.base "joint y").abs
  let mut out := #[]
  let mut last : List (String × Vec × Float) := []
  for x in c.calls do
    let some n := x.limb? | out := out.push x; continue
    let (limb,x) : Option Thing × Call := match limb? w who n with
      | some (_,h) => (some h,x)
      | none => if n == "head" then (none,x) else match arms.head? with
        | none => (none,x)
        | some h =>
          let m := (h.fact? "limb").getD ""
          let turn (q : Vec) : Vec := {q with y := (if h.base "joint y" < 0 then -1 else 1)*q.y.abs*squeeze}
          (some h,{x with ask := match x.ask with
            | .strike _ q way r s => .strike m (turn q) {way with y := if 0 ≤ q.y*(h.base "joint y") then way.y else -way.y} r s
            | .stay _ q r part => .stay m (turn q) r part
            | a => a})
    let some h := limb | continue
    let some (m,q,_) := spot? x | continue
    if !reaches w t h x then continue
    if (last.lookup m).any fun (p,u) => x.time - u < travel h (q - p).length + (if strikes? x then 0.1 else 0) then continue
    last := (m,q,x.time + x.long) :: last.filter (·.1 != m)
    out := out.push x
  return {c with calls := out}

/-- What a player without errors does with the chart in this body: the calls that fail, by their place in the order of the judgments, and the greatest value of the meter `tired` of each limb. `more`
are the rules that the calls of `brings` need. -/
def tried (w : World) (who : Id) (c : Chart) (more : Rule σ) (judge : Judge := {}) : List Nat × List (String × Float) := Id.run do
  let facts (t : Thing) := [("chart",c.name),("plays","tried")] ++ t.facts.filter fun f => f.1 != "chart" && f.1 != "plays"
  let w := {w with tick := min w.tick (1/120),things := w.things.modify who fun t => {t with facts := facts t}}
  let long := c.calls.foldl (fun m x => max m (x.time + x.long)) 0 + 1
  let l := World.reel (limbs ++ calls [c] judge ++ performs [c] "tried" .exact ++ more) w (w.ticks long) (fun _ => false)
  let grades := (happened l).filter fun (_,e) => e.kind == "call" && e.who == some who
  let weary := l.foldl (init := ([] : List (String × Float))) fun m w => w.things.foldl (init := m) fun m t =>
    if t.gone || !t.ties.any (fun (j,a,_) => j == who && a == "limb") then m else
      let n := (t.fact? "limb").getD ""
      (n,max ((m.lookup n).getD 0) (t.level "tired")) :: m.filter (·.1 != n)
  return (grades.toList.zipIdx.filterMap fun ((_,e),k) => if e.what == "miss" then some k else none,weary)

end Gamelib.World.Show
