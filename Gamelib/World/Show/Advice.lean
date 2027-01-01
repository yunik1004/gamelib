import Gamelib.World.Show.Input

/-! Find the best value of a setting from recordings of a player: how long a hold is, how near two taps are, how far a stick must go, how long an early press lives. Ask the player to do some acts,
record the
inputs, and give the acts that they meant. Each value plays all recordings through the rule `input`, so the advice fits the real rule and no copy of it.

Limits: the advice is as good as the recordings. A value must be one of `choices`. -/

namespace Gamelib.World.Show

/-- One recording: the inputs, and the verbs that the player meant, in their order. -/
structure Trial where
  log : Array Input
  means : List String
  deriving Repr, Inhabited

/-- The fewest verbs that one list has too much and the other one lacks. -/
def gaps (a b : List String) : Nat :=
  let row := a.foldl (init := (List.replicate (b.length + 1) 0)) fun row x =>
    (((row.zip (row.drop 1)).zip b).foldl (init := [0]) fun out (((d,up) : Nat × Nat),y) => (if x == y then d + 1 else max up (out.headD 0)) :: out).reverse
  a.length + b.length - 2*row.getLastD 0

/-- The verbs that a scheme makes of a recording. An order that goes on counts once. `scene` needs a body of player 0. -/
def heard (s : Scheme) (t : Trial) (scene : World) (more : Rule σ) : List String :=
  let long := ((t.log.back?.map (·.time)).getD 0) + 1
  let free := ["look","holding","unseen"]
  let (_,out) := (World.reel (input [s] (recorded t.log) ++ more) scene (scene.ticks long)).foldl (init := (([] : List String),([] : List String))) fun (old,out) w =>
    let now := (w.orders.toList.filterMap fun o => if free.contains o.verb then none else some o.verb).eraseDups
    (now,(now.filter (!old.contains ·)).reverse ++ out)
  out.reverse

/-- Somebody who stands still, for recordings that need no game. -/
def still : World := {tick := 1/60,things := #[{name := "player",mass := 70,facts := [("player","0")]}]}

/-- The mistakes of each value over all recordings. `make` builds the scheme with a value. Give a `scene` and `more` rules if the answer of the game matters, as for an early press. -/
def scores (make : Float → Scheme) (choices : List Float) (trials : List Trial) (scene : World := still) (more : Rule Unit := .of "none" fun _ => #[]) : List (Float × Nat) :=
  choices.map fun x => (x,(trials.map fun t => gaps (heard (make x) t scene more) t.means).sum)

/-- The advice: the middle of the longest row of neighbors with the fewest mistakes, and these mistakes. So small errors of the next play do the least harm. Nothing without a choice. -/
def advice (l : List (Float × Nat)) : Option (Float × Nat) := do
  let least ← (l.map (·.2)).min?
  let (best,last) := l.foldl (init := (([] : List Float),([] : List Float))) fun (best,now) (x,n) =>
    if n == least then (best,x :: now) else (if best.length < now.length then now else best,[])
  let row := if best.length < last.length then last else best
  return (← row[row.length/2]?,least)

end Gamelib.World.Show
