import Gamelib.Simulation.DayLife

namespace GamelibTest.DayLife
open Gamelib Gamelib.DayLife

/-! ## Growers: a bakery garden with peas and a goat -/

inductive Sky where | sun | rain deriving Repr, DecidableEq, Inhabited
def year : Almanac Sky := {week := 5,seasons := [⟨"warm",10,[(.sun,1),(.rain,1)]⟩,⟨"cold",4,[(.sun,1)]⟩]}
def bean : Grower Sky where
  name := "bean"
  price := 4
  gives := [("beans",2)]
  days := 3
  again := some 2
  setup := 2
  when_ := {seasons := [0]}
  dies := true
  helps := [.rain]
def wheat : Grower Sky := {bean with name := "wheat",gives := [("grain",3)],days := 4,again := none}
#guard bean.harvests year 0 20 == [3,5,7,9] && bean.harvests year 0 9 == [3,5,7] && ({bean with most := some 2}).harvests year 0 20 == [3,5]
#guard bean.lastStart? year == some 6 && bean.harvests year 7 20 == [] && bean.harvests year 14 30 == [17,19,21,23]
#guard ({bean with days := 11}).lastStart? year == none
def price (k : String) : Nat := if k == "beans" then 3 else 5
#guard (bean.stay year price 0 14) == ⟨4,24,4,11⟩ && (bean.stay year price 0 14).profit == 20
-- Wheat is planted again on day 4 and day 8. The third one would die.
#guard (wheat.stay year price 0 14) == ⟨2,30,8,12⟩

def goat : Grower Sky where
  name := "goat"
  price := 30
  gives := [("milk",2)]
  days := 1
  again := some 1
  feed := [("hay",1)]
  patience := some 4
  mood := some {high := 10,start := 5,fade := 3,levels := [4,8],deeds := [⟨"care",1,true⟩]}
  bonus := [0,50,100]
def nights (g : Grower.Group Sky) (l : List Bool) : Option (Grower.Group Sky) := l.zipIdx.foldl (fun g (c,i) => g.bind (·.night year (some .sun) c (i+1))) (some g)
#guard ((nights (goat.plant 3 0) [true]).map (·.reap.1)) == some [("milk",3)]
-- The mood rises to its best level in three days. A missed day takes three points, and the fourth one in a row takes the goat.
#guard ((nights (goat.plant 3 0) [true,true,true]).map (·.percent)) == some 100
#guard ((nights (goat.plant 3 0) [true,true,true,false]).map (·.percent)) == some 50
#guard (nights (goat.plant 3 0) [false,false,false]).isSome && (nights (goat.plant 3 0) [false,false,false,false]).isNone
-- Rain does the care for beans, and the cold season ends them.
#guard ((bean.plant 1 0).night year (some .rain) false 1).map (·.grown) == some 1 && ((bean.plant 1 0).night year (some .sun) false 1).map (·.grown) == some 0
#guard ((bean.plant 1 9).night year (some .rain) true 10).isNone

/-! ## A student with a job. The week has no field, but it has hours, energy, money and an exam. -/

def term : DayLife Unit where
  calendar := {week := 7,seasons := [⟨"term",70,[]⟩]}
  coin := "euro"
  energy := 10
  dawn := 450
  acts := [{name := "read",energy := 2,minutes := 120,gains := [("page",20)],most := some 3},{name := "class",energy := 1,minutes := 180,at_ := "school",when_ := {weekdays := [0,1,2,3,4],from_ := 480,to := 900},gains := [("page",15)]},
    {name := "shift",energy := 4,minutes := 300,at_ := "cafe",when_ := {from_ := 900,to := 1100},gains := [("euro",45)]},{name := "rent",uses := [("euro",140)],gains := [("roof",1)],when_ := {weekdays := [6]}},
    {name := "print",uses := [("page",100)],gains := [("thesis",1)],after := 3},{name := "quiz",with_ := ["thesis"],odds := 50,gains := [("point",1)]}]
  -- A tired student who comes home late sleeps badly.
  rest s := if 1320 < s.minute then 6 else 10
  tune own a := if a.name == "read" && 0 < own "tablet" then {a with minutes := 60} else a
  way a b := if a == "moon" || b == "moon" then none else some 30
def start : DayLife.State Unit := term.begin_ [("euro",100)] "home"
#guard (term.follow start [.go "school",.act "class",.act "shift",.go "cafe",.act "shift",.go "moon",.go "cafe"]).2 == [(2,.elsewhere),(4,.closed),(5,.elsewhere),(6,.nothing)]
#guard (term.follow start [.act "read" 4,.act "read" 3,.act "read",.act "rent",.act "sing",.act "quiz",.act "print"]).2 == [(0,.limit),(2,.limit),(3,.closed),(4,.unknown),(5,.tool),(6,.goods)]
#guard (term.follow start [.wait 450,.wait 1441,.go "cafe",.wait 900,.act "shift"]).2 == [(0,.nothing),(1,.time)]
#guard ((term.follow start [.act "read" 3]).1.minute,(term.follow {start with store := [("tablet",1)]} [.act "read" 3]).1.minute) == (810,630)
def student (s : DayLife.State Unit) : List Do := [.act "rent",.act "print",.go "school"].take (if s.minute < 480 then 3 else 2) ++ [.act "class"] ++ (if s.minute < 900 then [.act "read"] else []) ++ [.go "cafe",.act "shift"].take (if s.minute < 1100 then 2 else 0)
def term1 : List (DayLife.State Unit) := term.live (term.wishing student) start 70
#guard term1.length == 70 && term1.all fun s => s.minute ≤ 1440
#guard (term1.getLast?.map fun s => 9 ≤ s.store.amount "roof" && 5 ≤ s.store.amount "thesis") == some true
-- A printed thesis takes three nights.
#guard (let s := (term.follow {start with store := [("page",100)]} [.act "print",.sleep,.sleep]).1; (s.store.amount "thesis",(term.night s).store.amount "thesis")) == (0,1)
-- Half of the quizzes work.
#guard (let s := (term.follow {start with store := [("thesis",1)]} [.act "quiz" 400]).1; 150 ≤ s.store.amount "point" && s.store.amount "point" ≤ 250)

-- With errands, the student never travels for nothing: on a day without classes the way to school is refused.
def errand (_ : DayLife.State Unit) : List (String × List Do) := [("school",[.act "class"]),("cafe",[.act "shift"]),("",[.act "read"]),("home",[.sleep])]
#guard term.errands errand start == some (.go "school") && term.errands errand {start with day := 5} == some (.act "read") && term.errands errand {start with day := 5,minute := 900} == some (.go "cafe")
#guard term.errands errand {start with place := "cafe",minute := 1420} == none

/-! ## Helpers, feed and groups -/

def farm : DayLife Sky where
  calendar := year
  acts := []
  growers := [bean,wheat,goat]
  energy := 12
  helpers own g := if g.name == "bean" then 4*own "pipe" else 0
  room own g := if g.name == "goat" then own "stable" else 1000
def yard : DayLife.State Sky := {farm.begin_ [("coin",100),("pipe",1),("stable",1),("hay",1)] with sky := some .sun}
#guard (farm.follow yard [.start "goat" 2,.start "goat" 1,.tend 0,.tend 0,.tend 1,.reap 0,.start "yak" 1,.start "bean" 30]).2 == [(0,.room),(3,.nothing),(4,.unknown),(5,.nothing),(6,.unknown),(7,.goods)]
-- Pipes water four of six beans, so the player pays energy for two of them.
#guard (let s := (farm.follow yard [.start "bean" 3,.start "bean" 1,.tend 1]).1; (s.energy,farm.helped s,farm.content s)) == (4,[3,1],[0,1])
#guard (let s := (farm.follow {yard with energy := 20} [.start "bean" 6]).1; (farm.helped s,farm.content s,(farm.follow s [.tend 0]).1.energy)) == ([4],[],6)
-- After a harvest that ends its group, the marks of the later groups stay right.
#guard (let old : Grower.Group Sky := {wheat.plant 1 0 with grown := 4}
  let s := (farm.follow {yard with groups := [old,bean.plant 1 0]} [.tend 1,.reap 0]).1; (s.fed,s.groups.length,s.store.amount "grain")) == ([0],1,3)
-- Beans and wheat in one pool share its room.
#guard (({farm with growers := [{bean with pool := "bed"},{wheat with pool := "bed"}],room := fun _ _ => 5} : DayLife Sky).follow yard [.start "bean" 3,.start "wheat" 3,.start "wheat" 2]).2 == [(1,.room)]
-- The cold season kills the beans, and the state counts them.
#guard (farm.night (farm.follow (farm.begin_ [("coin",100)] "" (.ofSeed 0) 9) [.start "bean" 2]).1).lost == [("bean",2)]

example {s t : DayLife.State Sky} (h : farm.spend s 3 5 = .ok t) : t.energy + 3 = s.energy := (farm.spend_ok h).1
end GamelibTest.DayLife
