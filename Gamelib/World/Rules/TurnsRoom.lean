import Gamelib.Space.Climb
import Gamelib.World.Rules.TurnsText
import Std.Data.HashMap

/-! Ways over a map of rooms: the floors of a run, the systems of a star map, or the towns of a land. A room is any thing. Its ties `way` lead to other rooms. The tie `room` of a traveller names
the room in which it is, and the order `enter` with a target goes to the next one. The event `entered` tells it. What a room holds is the business of other rules: a reaction to `entered` can call
enemies, give goods, open a shop or heal.

A traveller without a room can enter a room with the stat `entry`. While the stat `shut` of the room or of the traveller is above 0, nobody leaves it, for example as long as enemies live. Things
with a tie `follows` go with the traveller. If the traveller and the room have bodies, the traveller moves beside the room, `aside` meters along its first axis. -/

namespace Gamelib.World.Rules.Turns
open Text

/-- The room of somebody. -/
def roomOf (w : World) (i : Id) : Option Id := (w.thing? i).bind fun t => (t.ties.find? fun (_,a,x) => a == "room" && 0 < x).map (·.1)
/-- The rooms that somebody can enter now. -/
def nextRooms (w : World) (i : Id) : Array Id := match roomOf w i with
  | some r => if 0 < w.stat r "shut" || 0 < w.stat i "shut" || w.stat i "act" 1 ≤ 0 && w.stat i "asked" ≤ 0 then #[] else
      (((w.thing? r).map (·.ties)).getD []).toArray.filterMap fun (j,a,x) => if a == "way" && 0 < x && (w.thing? j).isSome then some j else none
  | none => (w.all.filter fun (_,t) => 0 < t.base "entry").map (·.1)

/-- Things for a drawn map. The first room gets the number `base`, so add them in this order to the world. The rooms of the lowest floor are entries. -/
def roomsOf (m : Climb R) (base : Id) (room : R → Thing) : Array Thing := Id.run do
  let mut out := #[]
  let mut first := base
  for f in m.floors, k in [0:m.floors.length] do
    for n in f do
      let t := room n.room
      out := out.push {t with ties := t.ties ++ n.next.map fun j => (first + f.size + j,"way",1),stats := (if k = 0 then [("entry",1)] else []) ++ ("floor",k.real + 1) :: t.stats}
    first := first + f.size
  return out

/-- Go through a map of rooms with the order `enter`. Somebody without a room takes one with the stat `entry`, and later only the ties `way` lead on. Nobody leaves a room while its stat `shut` is
above 0. -/
def rooms : Rule Unit := .of "rooms" fun w => Id.run do
  let mut out : Array Change := #[]
  for o in w.orders do
    if o.verb != "enter" then continue
    let some r := o.target | continue
    if !(nextRooms w o.who).contains r || w.stat o.who "act" 1 ≤ 0 then
      out := out.push (.event {kind := "cannot",who := some o.who,whom := some r,what := "enter>way"})
      continue
    let band := (w.all.filter fun (i,t) => i != o.who && 0 < t.tie o.who "follows").map (·.1)
    for i in #[o.who] ++ band do
      let some t := w.thing? i | continue
      for (j,a,x) in t.ties do if a == "room" && 0 < x then out := out.push (.tie i j "room" (-x))
      out := out.push (.tie i r "room" 1)
      if let some x := w.thing? r then
        if !x.parts.isEmpty && !t.parts.isEmpty then out := out.push (.place i {t.frame with at_ := x.frame.toWorld ⟨x.base "aside",0,0⟩ + ⟨0,0,t.at_.z - t.foot.z⟩})
    out := out ++ #[.event {kind := "entered",who := some o.who,whom := some r},.event {kind := "used",who := some o.who,whom := some r,what := "enter"}]
  return out

/-! ## A player who plans the whole way

Measured on 400 random maps of 12 floors with a last fight, the same maps for each player: by chance 27 wins, the best next room 98, the plan 240, and the plan itself expected 234. With other seeds
it was 26, 105, 234 and 233. In this game `visit` was exactly the rule of the rooms. A player with wrong numbers in `visit` plans worse, so count them in real fights. -/

/-- How a player thinks about a way over rooms. `S` is what counts on the way, for example health, coins and the strength of the cards, in small whole numbers.
* `state` reads it from the world.
* `visit` lists what can come out of a room, with the chances, which add up to 1. Count it in real fights, or write what the design promises. A shop can list the best buy.
* `over` ends the way early, for example without health. `worth` rates the end of a way, for example the chance to win the last fight. -/
structure Route (S : Type) where
  state : World → Id → S
  visit : World → Id → S → List (Float × S)
  over : S → Bool := fun _ => false
  worth : S → Float

namespace Route
variable {S : Type} [BEq S] [Hashable S] (r : Route S)

/-- The mean worth of the best way through this room and everything after it. `fuel` is the greatest number of rooms on a way. -/
def value (w : World) : Nat → Id → S → StateM (Std.HashMap (Id × S) Float) Float
  | 0,_,s => pure (r.worth s)
  | fuel+1,room,s => do
    if let some x := (← get)[(room,s)]? then return x
    let next := ((((w.thing? room).map (·.ties)).getD []).filter fun (j,a,x) => a == "way" && 0 < x && (w.thing? j).isSome).map (·.1)
    let mut sum := 0
    for (p,t) in r.visit w room s do
      let mut best := r.worth t
      if !r.over t then for j in next, k in [0:next.length] do
        let x ← value w fuel j t
        if k = 0 || best < x then best := x
      sum := sum + p*best
    modify (·.insert (room,s) sum)
    return sum

/-- All rooms that somebody can enter now, with the mean worth of the best way through each. It looks at every way to the end, and it is as good as `visit` is true. -/
def ponder (w : World) (i : Id) (fuel : Nat := 100) : Array (Id × Float) :=
  ((nextRooms w i).mapM (m := StateM (Std.HashMap (Id × S) Float)) fun room => return (room,← r.value w fuel room (r.state w i))).run' {}

end Route

/-- Let each traveller with the fact `guide` equal to `name` go through the rooms by its plan. It makes a new plan in each room, `rest` seconds after it came in, so the room can work first. -/
def guides {S : Type} [BEq S] [Hashable S] (name : String) (r : Route S) (rest : Float := 0.5) : Rule (Array (Id × Float)) := .keep s!"guides {name}" (fun _ => #[]) fun w since => Id.run do
  let since := since.filter (fun (i,_) => !w.events.any fun e => e.kind == "entered" && e.who == some i) ++
    w.events.filterMap fun e => if e.kind == "entered" then e.who.map (·,w.time) else none
  let mut out := #[]
  for (i,t) in w.all do
    if t.fact? "guide" != some name || since.any (fun (j,at_) => i == j && w.time < at_ + rest - 1e-9) || w.orders.any (·.who == i) then continue
    let best := (r.ponder w i).foldl (init := (none : Option (Id × Float))) fun b x => if b.all (·.2 < x.2) then some x else b
    if let some (room,_) := best then out := out.push (.order {who := i,verb := "enter",target := some room})
  return (out,since)

end Gamelib.World.Rules.Turns
