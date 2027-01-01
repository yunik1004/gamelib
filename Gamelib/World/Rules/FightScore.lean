import Gamelib.World.Rules.FightTool

/-! A score for varied fights. Whoever has the meter `style` gets points for blows that land, for a parry and for a late dodge. The same move again gives less, and a hit takes points away.
The rule only reads events, so it counts the attacks of every other rule.

Limits: a move counts by its name, so two attacks of one name are the same move. -/

namespace Gamelib.World.Rules.Fight

/-- `points` lists moves by their names, and every other move gives `other`. `fresh` holds factors by the number of the same move among the last `memory` ones, and the last entry holds for
all greater numbers. Each further target of the same move adds the part `crowd`. `ranks` are names with their least points, from the lowest one on. `drain` holds the loss in a second below
the first rank, in the first rank, and so on. After harm the part `keeps` stays. -/
structure Style where
  points : List (String × Float) := []
  other : Float := 10
  parry : Float := 20
  saved : Float := 20
  memory : Nat := 6
  fresh : Array Float := #[1,0.5,0.25,0]
  crowd : Float := 0.25
  ranks : List (String × Float) := []
  drain : Array Float := #[5]
  keeps : Float := 0.5
  deriving Repr, BEq, Inhabited

private def last (l : Array Float) (k : Nat) (other : Float) : Float := l.getD (min k (l.size-1)) other

/-- The number of ranks that these points reach. -/
def Style.rank (s : Style) (points : Float) : Nat := s.ranks.countP (·.2 ≤ points)
/-- The points for a move after the moves in `old`. -/
def Style.gain (s : Style) (old : List String) (move : String) (targets : Nat) : Float :=
  ((s.points.lookup move).getD s.other)*last s.fresh (old.count move) 1*(1 + s.crowd*(targets.real - 1))

/-- The memory holds the last moves of everybody. The fact `rank` holds the name of the present rank, and the event `rank` tells about a change. -/
def style (s : Style := {}) : Rule (Array (Id × List String)) := .keep "style" (fun _ => #[]) fun w l => Id.run do
  let mut out := #[]
  let mut l := l
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    let some m := t.meter? "style" | continue
    let mut old := ((l.find? (·.1 == i)).map (·.2)).getD []
    let mut gain : Float := 0
    let mine := w.events.filter fun e => e.kind == "landed" && e.who == some i
    for name in (mine.map (·.what)).toList.eraseDups do
      gain := gain + s.gain old name (mine.countP (·.what == name))
      old := (name :: old).take s.memory
    for e in w.events do
      if e.whom == some i && e.kind == "parried" then gain := gain + s.parry
      if e.who == some i && e.kind == "saved" then gain := gain + s.saved
    let rank := s.rank m.value
    let harmed := w.hits.any fun h => h.target == i && 0 < h.amount
    let loss := if harmed then m.value*(1 - s.keeps) else last s.drain rank 0*w.tick
    out := out.push (.fill i "style" (gain - loss))
    let name := if rank == 0 then "" else ((s.ranks[rank-1]?).map (·.1)).getD ""
    if (t.fact? "rank").getD "" != name then out := out ++ #[.learn i "rank" name,.event {kind := "rank",who := some i,at_ := t.at_,what := name,amount := rank.real}]
    l := (l.filter (·.1 != i)).push (i,old)
  return (out,l)

end Gamelib.World.Rules.Fight
