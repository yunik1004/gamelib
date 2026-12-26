import Gamelib.Verification.Balance.Roster

open Gamelib Lab Roster

/-! A rowing club instead of a squad: eight regattas, two seats, tired rowers who rest, and a boat that the club improves. A race is one roll against the strength of the crew. -/
def club : Rules Nat := {missions := 8,strikes := 9,team := 2,most := 4,shop := ⟨[⟨"boat",[40,50],[]⟩]⟩,price := fun n m => 10+n+m.kind,upkeep := fun _ => 3}
def coach : Boss Nat := {hire := fun _ s => if s.members.length < 4 then some ⟨5,0,0⟩ else none,wish := fun _ _ => some 0,rank := fun _ m => m.kind+m.served,keep := 15}
/-- After a race both rowers rest for one regatta. A rower of strength one leaves for ever. -/
def race (n : Nat) (boat : List Nat) (team : List (Member Nat)) (d : Dice) : Report :=
  let won := (d.chance (min 95 (10*(boat.getD 0 0)+4*(team.map fun m => m.kind+m.served).sum))).1
  ⟨won,if won then 30 else 10,team.map fun m => if m.kind ≤ 1 then none else some (n%2)⟩
def seasons (n : Nat) (struck : Nat → State Nat → State Nat := fun _ s => s) : List (State Nat) := (List.range n).map fun k => run club coach race [⟨6,0,0⟩,⟨1,0,0⟩] 50 k struck

#guard (seasons 20).all fun s => s.results.length = 8 && s.stock.coins+s.stock.spent = 50+s.earned && s.members.length+s.lost.length = 2+s.hired
#guard (seasons 20).all fun s => s.lost.map (·.2.kind) == [1] && s.history.length = 8 && s.members.length ≤ 4
#guard ((seasons 20).any fun s => s.stock.level 0 = 1) && (run club {coach with hire := fun _ _ => none,keep := 0} race [⟨9,0,0⟩,⟨8,0,0⟩] 200 1).stock.level 0 = 2
example (seed : Nat) : Fair 50 2 (run club coach race [⟨6,0,0⟩,⟨1,0,0⟩] 50 seed (rob 3 1)) := run_fair club coach race _ 50 seed _ fun n _ h => rob_fair 3 1 n _ h
-- A robbed club loses exactly the named number of people, and a loss of everybody still ends the season.
#guard (seasons 5 (rob 3 1)).all fun s => (s.lost.filter (·.1 = 3)).length = 1 && s.members.length+s.lost.length = 2+s.hired
#guard (run {club with price := fun _ _ => 999} coach race [⟨6,0,0⟩] 0 1 (rob 0 5)).results == List.replicate 8 false
-- Nobody recruits above the limit or without money, and too little money pays what is there.
#guard (hire? club 0 {members := .replicate 4 ⟨1,0,0⟩,stock := {levels := [0],coins := 500}} ⟨5,0,0⟩).isNone && (hire? club 0 {members := [],stock := {levels := [0],coins := 14}} ⟨5,0,0⟩).isNone
#guard (hire? club 0 {members := [],stock := {levels := [0],coins := 15}} ⟨5,0,0⟩).any fun s => s.stock.coins = 0 && s.stock.spent = 15
#guard (pay ({members := [],stock := {levels := [],coins := 5}} : State Nat) 9).stock.coins = 0 && wealth (pay ({members := [],stock := {levels := [],coins := 5}} : State Nat) 9) = 5
-- The campaign stops after the last allowed loss.
#guard (run {club with strikes := 2} coach (fun _ _ _ _ => ⟨false,0,[]⟩) [⟨6,0,0⟩] 0 1).results == [false,false]
#guard home 4 [⟨1,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩] [none,some 2] == ([⟨2,1,2⟩,⟨3,1,0⟩],[(4,⟨1,0,0⟩)])
#guard sting club (seasons 40) (seasons 40 (rob 7 2)) = rate club (seasons 40)-rate club (seasons 40 (rob 7 2)) && rate club ([] : List (State Nat)) = 0
#guard (scores club (seasons 10)).length = 8 && (scores club (seasons 10)).all (·.2 = 10)
