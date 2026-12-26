import Gamelib.Simulation.RangeDuel

open Gamelib Lab RangeDuel

namespace RangeDuelTest

def c (s : Suit) (n : Nat) (t : Suit) (m : Nat) : Card := ⟨(s,n),(t,m)⟩
def rules : Rules := {cards := (List.replicate 15 (c .blade 2 .shield 1) ++ List.replicate 15 (c .gun 2 .step 1) ++ List.replicate 15 (c .shield 2 .star 1) ++ List.replicate 9 (c .step 2 .blade 1)).toArray}
def cut : Skill := {name := "Cut",phase := .attack,ranges := [.near],needs := [(.blade,3)],effects := [.dice 4]}
def cook : Fighter := {name := "Cook",health := 8,attack := 5,defense := 3,skills := [cut]}
def guard_ : Fighter := {name := "Guard",health := 9,attack := 4,defense := 4,skills := [{name := "Mend",phase := .defend,ranges := Range.all,needs := [(.shield,2),(.star,1)],effects := [.heal 2]}]}
def a : Team := ⟨"a",#[cook,guard_],#[("Water",[.heal 1]),("Sand",[.mark .weak 0])]⟩
def b : Team := ⟨"b",#[guard_,cook],#[]⟩
def prep : Prep := prepare rules [cook,guard_]

/-! ## Tables -/
#guard rules.issues [a,b] == []
#guard ({rules with good := 0} : Rules).issues [a] == [.noDie]
#guard ({rules with deal := 9,keep := 9} : Rules).issues [a] == [.noCards]
#guard rules.issues [⟨"none",#[],#[]⟩] == [.emptyTeam "none"]
#guard rules.issues [⟨"x",#[{cook with skills := [{cut with needs := [(.star,20)]}]}],#[]⟩] == [.neverReady "Cut"]
#guard rules.issues [⟨"x",#[{cook with skills := [{cut with ranges := []}]}],#[]⟩] == [.badSkill "Cut"]
#guard rules.issues [⟨"x",#[{cook with health := 0}],#[]⟩] == [.badFighter "Cook"]

/-! ## Moves -/
#guard walk .middle 2 1 .near .far == .near
#guard walk .middle 1 1 .near .far == .middle
#guard walk .near 1 0 .far .near == .middle
#guard walk .near 1 1 .far .far == .far
#guard walk .far 0 5 .far .near == .near
-- More steps than needed do not pass the goal.
#guard walk .near 9 0 .middle .near == .middle
-- The side with more steps can hold the distance.
#guard walk .middle 1 3 .far .middle == .middle

/-! ## Cards and dice -/
def hand : Array Nat := #[0,1,15,30]
#guard points rules hand [(0,false),(1,false)] .blade == 4
#guard points rules hand [(0,true),(1,false)] .blade == 2
#guard points rules hand [(9,false)] .blade == 0
def body : Body := {health := 8}
#guard fired rules cook body .attack .near hand [(0,false),(1,false)] == [cut]
#guard fired rules cook body .attack .far hand [(0,false),(1,false)] == []
#guard fired rules cook {body with marks := #[0,0,0,0,0,0,1]} .attack .near hand [(0,false),(1,false)] == []
#guard attackDice rules cook body .near hand [(0,false),(1,false)] [cut] == 13
-- Blades do not attack at the far distance.
#guard attackDice rules cook body .far hand [(0,false),(1,false)] [] == 0
#guard attackDice rules cook {body with marks := #[0,0,0,9,0,0,0]} .far hand [(2,false)] [] == 4
#guard defenseDice rules cook body hand [(3,false)] [] == 5

/-- Both sides have the same team. One side is weak and changes its character, and the other one uses a skill for the move. -/
def hook : Skill := {name := "Hook",phase := .move,ranges := Range.all,needs := [(.step,2)],effects := [.wound 2]}
def smith : Fighter := {name := "Smith",health := 8,attack := 4,defense := 4,skills := [hook]}
def crew : Team := ⟨"crew",#[smith,{smith with name := "Mason"}],#[]⟩
def weakSide : Side := {bodies := #[{health := 1},{health := 8}]}
def hookSide : Side := {bodies := #[{health := 8},{health := 8}],hand := #[45]}
def moved (one two : Side) : List (Nat × List Nat) :=
  let s : State := {one,two,range := .middle,pile := #[],dice := .ofSeed 1}
  let (_,s,_) := s.move (prepare rules crew.fighters.toList) (fun _ => crew) (fun _ => {}) {}
  [s.one,s.two].map fun x => (x.active,(x.bodies.map (·.health)).toList)
-- A skill for the move meets the character who stood in front before the move, whichever side uses it. So the numbers of the sides do not matter.
#guard moved weakSide hookSide == [(1,[0,8]),(0,[8,8])] && moved hookSide weakSide == (moved weakSide hookSide).reverse

/-- Two cards from the full deck with three points of blades: two cards with a two, or one of them and one card with a one. -/
def exact : Rat := (15*14/2 + 15*9 : Nat)/(54*53/2 : Nat)
#guard rules.ready cut 2 == exact
#guard rules.ready cut 1 == 0

/-! ## Battles -/
def plain : List Record := plays 300 (prep.play a b ({},{}))
-- The seeds decide everything, and `first` moves them.
def key (l : List Record) : List (Option Bool × Nat × List Int) := l.map fun x => (x.won,x.rounds,x.course.lead)
#guard key (plays 7 (prep.play a b ({},{})) 3) == key ((plain.drop 3).take 7)
#guard plain.all fun x => x.rounds ≤ rules.rounds && x.course.lead.length == x.rounds
#guard plain.all fun x => x.won.isSome || x.timed
#guard Forecast.fits (plain.flatMap (·.forecasts))
#guard Forecast.fits (opening rules cut (rules.ready cut 5) plain)
#guard !Forecast.fits (opening rules cut (rules.ready cut 4) plain)
-- A die with one more good face than the table is found.
#guard !Forecast.fits ((plays 100 (({prep with rules := {rules with good := 3,bad := 3}} : Prep).play a b ({},{}))).flatMap (·.forecasts))
-- A player who never attacks deals no damage, and a better player wins more often.
#guard (plays 50 (prep.play a b ({hide := true},{}))).all fun x => x.blows.all (!·.first)
#guard rate (plays 200 (prep.play a a ({},{slip := 60,skills := false}))) > 7/10
#guard (plays 20 (prep.play a a ({hide := true},{hide := true}))).all fun x => x.timed
-- No card appears twice and none gets lost: the first hands hold ten different cards.
#guard plain.all fun x => (x.hands.1 ++ x.hands.2).Nodup && x.hands.1.length == 5
#guard ((spread plain).map (·.2)).sum == 1

example (s : State) (hand pile used : Array Nat) (gifts : List Nat) (d : Dice) (h : hand.size = s.two.hand.size) :
    ({s with two := {s.two with hand,gifts},pile,used,dice := d} : State).view true = s.view true := view_hidden s hand pile used gifts d h

end RangeDuelTest
