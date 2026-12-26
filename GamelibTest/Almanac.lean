import Gamelib.Time.Almanac

namespace GamelibTest.Almanac
open Gamelib Gamelib.Almanac

/-! A night market on an island with two seasons, a week of four days and three kinds of weather. It is no farm. -/

inductive Sky where | clear | storm | fog deriving Repr, DecidableEq, Inhabited
def isle : Gamelib.Almanac Sky := {week := 4,seasons := [⟨"dry",5,[(.clear,3),(.fog,1),(.storm,0)]⟩,⟨"wet",3,[(.clear,1),(.storm,1)]⟩]}

#guard isle.yearLength == 8 && isle.period == 8
#guard (List.range 9).map isle.place == [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(0,0)]
#guard isle.dayOf 1 2 == 7 && isle.dayOf 0 0 1 == 8 && isle.season (isle.dayOf 1 2 3) == 1 && isle.year 17 == 2
#guard isle.seasonName 4 == "dry" && isle.seasonName 5 == "wet"
-- A weather of weight zero does not occur.
#guard isle.skies 0 == [.clear,.fog] && isle.skies 6 == [.clear,.storm]
#guard (List.range 200).all fun s => (isle.roll 0 (.ofSeed s)).1 != some .storm
#guard (List.range 200).countP (fun s => (isle.roll 5 (.ofSeed s)).1 == some .storm) ∈ List.range' 70 60
-- A calendar with other weekdays than days of the year repeats later, and an empty one stays defined.
#guard ({isle with week := 3} : Gamelib.Almanac Sky).period == 24
#guard ({seasons := []} : Gamelib.Almanac Sky).place 9 == (1-1,0) && ({seasons := [],week := 0} : Gamelib.Almanac Sky).period == 1

/-! ## Conditions -/

def ferry : When Sky := {weekdays := [1,3],sky := [.clear],from_ := 600,to := 660}
#guard ferry.at_ isle 1 (some .clear) 600 && !ferry.at_ isle 1 (some .clear) 660 && !ferry.at_ isle 2 (some .clear) 600 && !ferry.at_ isle 1 (some .fog) 600
#guard !ferry.at_ isle 1 none 600
#guard ferry.next? isle 0 == some 1 && ferry.next? isle 4 == some 5
#guard ({ferry with first := 6} : When Sky).next? isle 0 == some 7
#guard ({ferry with last := some 2} : When Sky).next? isle 2 == none
-- A storm never comes in the dry season, and empty hours allow nothing.
#guard ({seasons := [0],sky := [.storm]} : When Sky).next? isle 0 == none
#guard ({from_ := 600,to := 600} : When Sky).next? isle 0 == none
#guard ({yearDays := [7]} : When Sky).next? isle 8 == some 15 && ({yearDays := [8]} : When Sky).next? isle 0 == none
example (h : ({seasons := [0],sky := [.storm]} : When Sky).next? isle 0 = none) (day : Nat) : ({seasons := [0],sky := [.storm]} : When Sky).may isle day = false :=
  When.next?_none isle h (Nat.zero_le day)

/-! ## Rules -/

def stalls : List (When Sky × String) := [({yearDays := [2]},"feast"),({sky := [.storm]},"closed"),({weekdays := [0,1]},"fruit"),({},"tea")]
#guard isle.choose? stalls 2 (some .clear) == some "feast" && isle.choose? stalls 5 (some .storm) == some "closed" && isle.choose? stalls 5 (some .clear) == some "fruit"
#guard isle.idleRules stalls == [] && isle.uncovered stalls == []
-- A general rule in front hides all others.
#guard isle.idleRules (stalls.reverse) == [1,2,3]
#guard isle.uncovered (stalls.take 3) == [(3,some .clear),(3,some .fog),(6,some .clear),(7,some .clear)]
-- A shop that opens on day 20 is no idle rule, although the calendar repeats after 8 days.
#guard isle.idleRules [(({first := 20} : When Sky),0),({},1)] == []

def songs : List (When Sky) := [{to := 1080},{from_ := 1080}]
#guard isle.uneven? songs 360 1440 == none
#guard isle.uneven? [{to := 1080},{from_ := 1081}] 360 1440 == some (0,some .clear,1080)
#guard isle.uneven? [{to := 1080},{from_ := 1079}] 360 1440 == some (0,some .clear,1079)
#guard isle.uneven? [{to := 1080},{from_ := 1079}] 360 1440 1 2 == none

/-! ## Runs of weather. Three clear days of four, so the numbers can be checked by hand. -/

#guard isle.runChance (· == .clear) 1 0 1 == 3/4 && isle.runChance (· == .clear) 2 0 2 == 9/16
#guard isle.runChance (· == .clear) 2 0 3 == 9/16 + 1/4*9/16
#guard isle.runChance (· == .clear) 2 4 2 == 3/8 && isle.runChance (· == .storm) 1 0 5 == 0 && isle.runChance (· == .clear) 0 0 0 == 1

/-! ## Sources -/

def ways : List (Source String Sky) := [⟨"shell",{sky := [.storm]},[],0,false⟩,⟨"paint",{},["shell"],2,false⟩,⟨"moth",{seasons := [0],dates := [1]},[],0,false⟩,
  ⟨"herb",{seasons := [0]},[],3,true⟩,⟨"mask",{},["paint","moth"],1,false⟩]
#guard isle.earliest ways 0 6 "shell" == some 5 && isle.earliest ways 0 6 "paint" == some 7
-- The moth comes on day one, and the mask waits for the paint.
#guard isle.earliest ways 0 6 "mask" == some 8 && isle.earliest ways 2 6 "mask" == some 10
-- A chain that is longer than the depth, and a thing without a source.
#guard isle.earliest ways 0 2 "mask" == none && isle.earliest ways 0 6 "pearl" == none
-- The herb needs four days of the dry season, so the last start is day one.
#guard ways[3]!.last? isle == some 1 && isle.earliest ways 1 6 "herb" == some 4 && isle.earliest ways 2 6 "herb" == some 11
#guard isle.longestWait? ways "herb" 0 8 == some 9 && isle.longestWait? ways "pearl" 0 8 == none
#guard isle.longestWait? [⟨"comet",{last := some 3},[],0,false⟩] "comet" 0 5 == none
#guard isle.collect? ways 0 0 6 ["paint","moth"] == some [("moth",1),("paint",7)]
#guard isle.collect? ways 3 0 6 ["paint","moth"] == some [("moth",1),("paint",7)] && isle.collect? ways 9 0 6 ["paint","moth"] == some [("moth",1),("paint",15)]
#guard isle.collect? ways 0 0 6 ["paint","pearl"] == none

end GamelibTest.Almanac
