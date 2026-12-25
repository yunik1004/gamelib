import Gamelib.Simulation.RoundEconomy

/-! Rewards, purchases, saved money and matches of two teams. -/
namespace GamelibTest.RoundEconomy
open Gamelib RoundEconomy

private def e : RoundEconomy :=
  {kits := #[⟨"free",0⟩,⟨"light",2000⟩,⟨"full",4000⟩], start := 800, cap := 10000, win := 3000, loss := [1400,1900,2400]}
#guard e.issues == []

/-! ## Purchases -/

#guard [0,1999,2000,3999,4000].map (fun m => eager e {money := m}) == [0,0,1,1,2]
#guard [0,2000,3999,4000].map (fun m => patient e {money := m}) == [0,0,0,2]
-- A kept kit costs nothing.
#guard e.price {money := 0, kept := 2} 2 == 0 && e.price {money := 0, kept := 1} 2 == 4000 && eager e {money := 0, kept := 2} == 2
#guard e.afford {money := 9000} 1 == 1

/-! ## After a round -/

#guard e.settle {money := 4500} 2 true true == {money := 3500, losses := 0, kept := 2}
#guard e.settle {money := 4500} 2 true false == {money := 3500, losses := 0, kept := 0}
#guard e.settle {money := 4500, losses := 1} 2 false true == {money := 2400, losses := 2, kept := 0}
-- The ladder ends at its last step, and a won round takes one step off.
#guard (e.settle {money := 0, losses := 2} 0 false false) == {money := 2400, losses := 2} && (e.settle {money := 0, losses := 2} 0 true false).losses == 1
#guard (e.settle {money := 9000} 0 true false).money == 10000
example (p : Purse) (k : Nat) (w s : Bool) : (e.settle p k w s).money ≤ 10000 := e.settle_le p k w s
#guard e.recovery == some 3 && {e with loss := [100]}.recovery == none && {e with cap := 3000}.recovery == none
#guard e.tempting == [] && {e with win := 2000}.tempting == [2]

/-! ## Matches -/

private def fair (_ _ : Nat) : Rat := 1/2
private def match_ (odds : Nat → Nat → Rat) := e.play odds eager eager (.ofSeed 3)
-- The first team wins its attack, but not its defense.
#guard score (match_ fun _ _ => 1) == (12,12) && score (match_ fun _ _ => 0) == (12,12)
#guard (match_ fun _ _ => 1).length == 24 && ((match_ fun _ _ => 1).countP (·.firstAttacks)) == 12
-- New money after the change of sides.
#guard ((match_ fair)[12]?).any (·.money == (800,800)) && ((match_ fair)[0]?).any (·.money == (800,800))
#guard (List.range 30).all fun s => let (a,b) := score (e.play fair eager patient (.ofSeed s)); a ≤ 13 && b ≤ 13 && (a == 13 || b == 13 || a+b == 24)
-- A policy that asks for a kit without the money gets the best possible one.
#guard ((e.play fair (fun _ _ => 2) (fun _ _ => 9) (.ofSeed 0)).head?).any fun r => r.first == 0 && r.second == 0

private def steep (a d : Nat) : Rat := if a = d then 1/2 else if a < d then 1/20 else 19/20
-- A steep price list lets the winner of a round win the next one too.
#guard (e.report fair eager eager 300).chained < 11/20 && 13/20 < (e.report steep eager eager 300).chained
-- A team that saves plays fewer rounds in a row without the best kit.
#guard (e.report steep patient patient 300).poor < (e.report steep eager eager 300).poor
#guard (e.report (fun _ _ => 1) eager eager 5).attack == 1 && (e.report (fun _ _ => 1) eager eager 5).first == 1/2
#guard (e.report fair eager eager 0) == {first := 0, opening := 0, chained := 0, level := 0, poor := 0, attack := 0}

/-! ## Wrong rules -/

#guard {e with kits := #[⟨"free",100⟩,⟨"full",4000⟩]}.issues == [.prices] && {e with kits := #[]}.issues == [.prices]
#guard {e with kits := #[⟨"free",0⟩,⟨"a",2000⟩,⟨"b",2000⟩]}.issues == [.prices]
#guard {e with cap := 3000}.issues == [.unaffordable "full"]
#guard {e with loss := [1900,1400]}.issues == [.ladder] && {e with loss := []}.issues == [.ladder]
#guard {e with keep := 101}.issues == [.numbers] && {e with goal := 25}.issues == [.numbers] && {e with half := 0}.issues == [.numbers]
end GamelibTest.RoundEconomy
