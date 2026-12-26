import Gamelib.Verification.Balance.Luck

open Gamelib Lab

namespace BalanceLuckTest

#guard series (1/2) 3 == 1/2
#guard series (3/5) 1 == 3/5
#guard series (3/5) 2 == 81/125
#guard race (3/5) 0 0 == 1
#guard race (3/5) 2 0 == 0
#guard series 1 4 == 1 && series 0 4 == 0
#guard seriesFor (3/5) (7/10) == some 4
#guard seriesFor (1/2) (51/100) 8 == none
#guard luckShare (1/2) == 1 && luckShare 1 == 0 && skillShare (3/4) == 1/4

def course (l : List Int) (won : Option Bool := some true) : Course := ⟨l,won⟩
-- The winner leads from the third round on. A tie is no lead.
#guard (course [1,0,2,3]).settled == 2
#guard (course [1,2,3]).settled == 0
#guard (course [3,2,-1]).settled == 3
#guard (course [-1,-2] (some false)).settled == 0
#guard (course [-4,2,-1,5]).deepest == 4 && (course [-4,2,-1,5]).swings == 3
#guard (course [4,-2] (some false)).deepest == 4
#guard (course [2,0,3]).swings == 0
#guard early [course [1,1,1,1],course [-1,-1,-1,1],course [1,1] none] (1/2) == 1/2
#guard comebacks [course [-5,1],course [-4,1],course [-9] none] 5 == 1/2
#guard early [] 1 == 0

/-- A fair coin and a coin with a small fault. -/
def tosses (percent n first : Nat) : List Forecast := (List.range n).map fun k => .event (1/2) ((Dice.ofSeed (first+k)).chance percent).1
#guard ((List.range 20).countP fun s => !Forecast.fits (tosses 50 2000 (3000*s))) == 0
#guard ((List.range 20).countP fun s => !Forecast.fits (tosses 57 2000 (3000*s))) == 20
#guard Forecast.gap [⟨2,1,5⟩,⟨1,1/2,0⟩] == (2,3/2)
-- A sure event that does not happen never fits.
#guard !Forecast.fits [.event 1 false]
#guard Forecast.fits [.event 1 true]

example (p : Rat) : race p 3 2 + race (1-p) 2 3 = 1 := race_opposite p 3 2 (by decide)

end BalanceLuckTest
