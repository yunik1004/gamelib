import Gamelib.Verification.Balance.Sample

/-! Compare the skill of players with the things that they own, such as cards, weapons or levels.

A `Ladder` holds one result for each player with each kit. `overtakes` lists each case in which a weaker player with a stronger kit passes a better player. `Ladder.split` tells how much of the spread
comes from skill and how much from the kits. The results come from your simulation or from records, so the answers cover the listed players and kits only. -/

namespace Gamelib.Lab

/-- `players` runs from the weakest to the best player, and `kits` lists what a player can own. `result p k` is the result of the player at position `p` with the kit at position `k`. A greater result
is better. The table stores each result once. -/
structure Ladder where
  players : List String
  kits : List String
  results : List (List Rat)
  deriving Repr, DecidableEq, Inhabited

/-- Fill the table. `result` runs once for each player and kit. -/
def Ladder.of {P K : Type} (players : List (String × P)) (kits : List (String × K)) (result : P → K → Rat) : Ladder :=
  ⟨players.map (·.1),kits.map (·.1),players.map fun p => kits.map fun k => result p.2 k.2⟩

/-- A weaker player with one kit and a better player with another kit, together with both results. -/
structure Overtake where
  weaker : String
  with_ : String
  better : String
  against : String
  results : Rat × Rat
  deriving Repr, DecidableEq, Inhabited

namespace Ladder
variable (l : Ladder)

/-- A table needs players, kits and one result for each pair. An empty table would pass each check. -/
def complete : Bool := !l.players.isEmpty && !l.kits.isEmpty && l.results.length = l.players.length && l.results.all (·.length = l.kits.length)

/-- Each result with the position of the player and the name of the kit. -/
def cells : List (Nat × String × Rat) := l.results.zipIdx.flatMap fun (row,p) => (l.kits.zip row).map fun (k,x) => (p,k,x)

/-- Cases in which a kit moves a player past a better one who stands more than `steps` places higher. With zero steps, no kit may pass anybody. A tie does not count. -/
def overtakes (steps : Nat := 0) : List Overtake :=
  l.cells.flatMap fun a => l.cells.filterMap fun b =>
    if a.1+steps < b.1 && b.2.2 < a.2.2 then some ⟨l.players.getD a.1 "",a.2.1,l.players.getD b.1 "",b.2.1,(a.2.2,b.2.2)⟩ else none

/-- Without an entry, no listed kit moves a player up by more than `steps` places. -/
theorem overtakes_nil {l : Ladder} {steps : Nat} (h : l.overtakes steps = []) {a b : Nat × String × Rat} (ha : a ∈ l.cells) (hb : b ∈ l.cells)
    (above : a.1+steps < b.1) : a.2.2 ≤ b.2.2 := by
  have := List.filterMap_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp h a ha) b hb
  simp only [above,decide_true,Bool.true_and,decide_eq_true_eq,ite_eq_right_iff,reduceCtorEq,imp_false] at this
  exact Rat.not_lt.mp this

/-- For each player, the result with the best kit divided by the result with the worst one. A result that is not positive gives `none`. -/
def worth : List (String × Option Rat) := (l.players.zip l.results).map fun (p,row) => (p,do
  let high ← row.max?
  let low ← row.min?
  if 0 < low then some (high/low) else none)

/-- Shares of the spread of all results. `skill` belongs to the players, `kit` to the kits and `both` to kits that help some players more than others. The sum is one. -/
structure Split where
  skill : Rat
  kit : Rat
  both : Rat
  deriving Repr, DecidableEq, Inhabited

/-- Split the sum of the squared distances from the mean (a two-way analysis of variance with one result in each cell). Each player and each kit counts the same. The answer is `none` for an incomplete
table and for a table without a spread. The shares depend on the listed players: a wider range of players gives skill a larger share. -/
def split : Option Split :=
  if !l.complete then none else
  let square (x : List Rat) : Rat := (x.map fun a => a*a).sum
  let rows := l.results.map mean
  let columns := (List.range l.kits.length).map fun k => mean (l.results.map (·.getD k 0))
  let all := mean rows
  let total := square (l.results.flatten.map (· - all))
  if total = 0 then none else
  some {
    skill := square (rows.map (· - all))*l.kits.length/total
    kit := square (columns.map (· - all))*l.players.length/total
    both := square ((l.results.zip rows).flatMap fun (row,r) => (row.zip columns).map fun (x,c) => x-r-c+all)/total}
end Ladder
end Gamelib.Lab
