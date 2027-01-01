import Gamelib.Verification.Balance.Choice

/-! Choices with a known answer: a safe and a risky way, a pot, defeats, streaks, one supply and rules that meet. -/
namespace GamelibTest.BalanceChoice
open Gamelib.Lab

-- New, usual and expert players. The risk pays only for good players.
def safe : Way := ⟨"safe",[5,5,5]⟩
def risky : Way := ⟨"risky",[1,5,12]⟩
#guard choices [safe,risky] 0 == ["safe"] && choices [safe,risky] 1 == ["safe","risky"] && choices [safe,risky] 2 == ["risky"]
#guard unused [safe,risky] == [] && obvious? [safe,risky] == none
-- The prize is so high that the safe way is for nobody.
def rich : Way := ⟨"risky",[6,15,40]⟩
#guard unused [safe,rich] == ["safe"] && obvious? [safe,rich] == some "risky"
#guard unused [safe,rich] (margin := 1) == [] && obvious? [safe,rich] (margin := 1) == none
-- Nobody takes the third way, but the other two still ask for a decision.
#guard unused [safe,risky,⟨"long",[4,4,4]⟩] == ["long"] && obvious? [safe,risky,⟨"long",[4,4,4]⟩] == none
-- A way that is closed in some situation, a single way and no way.
#guard choices [safe,⟨"key",[9]⟩] 1 == ["safe"] && unused [safe,⟨"key",[9]⟩] == []
#guard obvious? [safe] == none && obvious? [] == none && unused [] == []
-- The best of all four ways changes, but an offer without `risky` is always `safe`.
#guard dullOffers [safe,risky,⟨"long",[4,4,4]⟩,⟨"slow",[3,3,3]⟩] == [["safe","long","slow"]]
#guard dullOffers [safe,risky,⟨"long",[4,4,4]⟩] 2 == [["safe","long"]] && dullOffers [safe,⟨"long",[4,4,4]⟩] 2 1 == []
#guard dullOffers [safe,risky] == [] && dullOffers [] == []

-- The last stretch must be the hardest one, and one stretch alone has no climax.
#guard endsHighest [1/10,1/5,1/2] && endsHighest [1/10,3/10,1/2] (1/5) && !endsHighest [1/10,3/10,1/2] (1/4)
#guard !endsHighest [1/2,1/10,1/2] && !endsHighest [1/2,1/10] && !endsHighest [1/2] && !endsHighest []

-- Counts of lost games for each stretch.
#guard endsHighest [2,0,3,9] && endsHighest [2,0,3,9] (gap := 6) && !endsHighest [2,0,3,9] (gap := 7) && !endsHighest [9,4,3,2]

-- The value is 5/2/sqrt(800) = 0.0884 for 400 games, and never above one.
#guard noise 400 == 89/1000 && noise 100 (z := 2) == 142/1000 && noise 0 == 1 && noise 1 == 1
def roads : List Way := [⟨"safe",[48/100,45/100]⟩,⟨"short",[52/100,60/100]⟩]
#guard unused roads == ["safe"] && unused roads (noise 400) == [] && unused roads (noise 10000) == ["safe"]
#guard Defeat.slowest [⟨1/2,30,1,10⟩,⟨1/10,17,3,50⟩] == 53 && Defeat.slowest [] == 0

#guard wishless [2,9,5] 10 == 1/10 && wishless [2,3] 10 == 7/10
-- The gain after the end does not count, and a gain at the end does.
#guard wishless [2,12] 10 == 8/10 && wishless [10] 10 == 0 && wishless [] 10 == 1 && wishless [] 0 == 0
#guard undecided [3,8,10,10] 7 == 3/4 && undecided [3,8,10,10] 8 == 1/2 && undecided [3,3,4] 8 == 0 && undecided [] 0 == 0

/-- Doubles at each step with a falling chance. -/
def pot : Pot := {start := 10,steps := [⟨9/10,20⟩,⟨7/10,40⟩,⟨4/10,80⟩,⟨2/10,160⟩]}
#guard (List.range 5).map pot.worth == [10,18,252/10,2016/100,8064/1000]
#guard pot.best? == some 2 && pot.issues == []
-- A slip that leaves half of the pot: 10/2 with the chance 1/10, then 20/2 with the chance 9/10*3/10.
#guard ({pot with keep := 1/2} : Pot).worth 2 == 252/10+5/10+27/10
#guard ({pot with steps := pot.steps.map fun s => {s with chance := 9/10}} : Pot).issues == [.always]
#guard ({pot with steps := pot.steps.map fun s => {s with chance := 4/10}} : Pot).issues == [.never]
#guard ({pot with steps := [⟨9/10,20⟩,⟨9/10,20⟩,⟨1/10,30⟩]} : Pot).issues == [.flat 2]
#guard ({steps := []} : Pot).issues == [.malformed] && ({steps := [⟨11/10,5⟩]} : Pot).issues == [.malformed] && ({pot with keep := 2} : Pot).issues == [.malformed]
-- After the last step nothing more comes.
#guard pot.worth 9 == pot.worth 4
example {j : Nat} (h : j ≤ 4) : pot.worth j ≤ pot.worth 2 := Pot.best?_max (by decide +kernel) h

def defeats : List Defeat := [⟨95/100,60,1,0⟩,⟨1/2,30,1,10⟩,⟨4/5,50,1,0⟩,⟨1/10,17,0,50⟩]
#guard Defeat.close defeats == 1/2 && Defeat.close defeats (9/10) == 1/4 && Defeat.close [] == 0
-- 3 s of waiting, 10 s and 17 s of known parts, in 160 s. A next try repeats at most what the lost one played.
#guard Defeat.wasted defeats == 30/160 && Defeat.wasted [] == 0

#guard Streak.endless 40 [{name := "jab",pause := 12},{name := "slam",pause := 41},{name := "kick",pause := 40,stale := some 3},{name := "hook",pause := 40}] == ["jab","hook"]
#guard neglected [("heal",90),("attack",10)] (1/5) == ["attack"] && neglected [("heal",60),("attack",40)] (1/5) == []
#guard neglected [("heal",0),("attack",0)] (1/5) == ["heal","attack"]
#guard feigned 64 [("fall in the last battle",95),("last place until the final lap",66),("lost first round",40)] (margin := 5) == ["fall in the last battle"]
#guard feigned 64 [("even",64)] == [] && feigned 64 [("a little more",65)] == ["a little more"]
def rules : List (String × String) := [("fire","grass"),("wind","fire"),("grass","you"),("you","wind"),("ice","ice"),("ice","steam")]
#guard loners ["fire","grass","wind","you","ice"] rules == ["ice"]
#guard loners ["fire","grass"] rules (least := 1) == [] && loners ["fire","grass"] rules == ["fire","grass"]
end GamelibTest.BalanceChoice
