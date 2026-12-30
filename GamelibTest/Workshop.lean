import Gamelib.Simulation.Workshop.Audit

namespace GamelibTest.Workshop
open Gamelib Gamelib.Workshop

/-! ## A row of five cells: crate, board, shelf, bin and hatch -/

private def row (n : Nat) : Array (Array (Nat × Bool)) := (Array.range n).map fun c =>
  ((if 0 < c then [(c-1,false)] else []) ++ if c+1 < n then [(c+1,false)] else []).toArray
private def line (touch : List (List Nat)) (cells : Nat := 5) : Layout := {floors := #[{links := row cells,touch := (touch.map (·.toArray)).toArray}],spans := #[(0,0,#[])]}
private def cut : Step := {name := "cut",at_ := "board",inputs := [("root",1)],output := "cut root",work := 40}
private def snack : Dish := {item := "cut root",price := 10,tip := 10,patience := 1000}
private def base : Workshop := {
  stations := [⟨"crate",.crate "root"⟩,⟨"board",.bench "board"⟩,⟨"shelf",.shelf⟩,⟨"bin",.bin⟩,⟨"hatch",.hatch⟩]
  steps := [cut],dishes := [snack],stream := {every := 1000,least := 1,most := 1}
  layout := line [[0],[1],[2],[3],[4]],starts := [0],time := 200}
private def one : Staff := {workers := 1}
private def play (w : Workshop) (c : Staff := one) (seed : Nat := 0) : Round := w.engine.play c seed

#guard base.issues == []
-- Take 3 ticks, walk 5, put 3, work 40, take 3, walk 15 and put 3. The simulated worker needs no tick more than the lower limit.
#guard (play base).waits[0]? == some (0,71)
#guard base.engine.lead "cut root" == 3+5+3 + 40 + 3+15+3
#guard base.late == ([],[])
private def hasty (patience : Nat) (c : Staff := one) : List String × List String := ({base with dishes := [{snack with patience}]} : Workshop).late c
#guard hasty 71 == (["cut root"],["cut root"]) && hasty 72 == ([],[])
-- Between the lower limit and the time of a slow team, nobody knows whether another team makes it.
#guard hasty 72 {workers := 1,pause := 40} == ([],["cut root"])
#guard base.alone? "cake" == none
-- The price and the tip for the remaining time. No round without a worker serves anything.
#guard let x := play base; x.score == 10*(x.served.sum : Int) + x.tips && x.served == #[2] && x.waits.size == 2
#guard (play base {workers := 0}).score == 0
#guard play base == play base
-- Each tick of a worker has one use.
#guard let x := play base; x.workers.all fun t => t.work + t.haul + t.walk + t.stuck + t.idle == base.time

/-! ## Limits -/

#guard base.engine.limits 1 |>.any fun l => l.name == "hands" && l.cap == 200 && l.uses == [72]
#guard base.engine.limits 1 |>.any fun l => l.name == "board" && l.cap == 200 && l.uses == [40]
-- The way back from the hatch to the crate counts with the height above the crate.
#guard base.engine.limits 1 |>.any fun l => l.name == "hands and ways to crate" && l.cap == 220 && l.uses == [92]
#guard base.engine.bound 1 == 40 && base.engine.bound 2 == 80 && base.engine.bound 4 == 100
#guard (base.twin "board").engine.bound 4 == 180 && (base.twin "oven").stations == base.stations
#guard [1,2,3].all fun n => (base.engine.rounds {one with workers := n} 5).all fun x =>
  (base.engine.limits n).all (·.holds x.served.toList) && x.score ≤ base.engine.bound n
#guard most [(10,5),(7,5)] [⟨"a",20,[4,3]⟩] == 50 && most [(10,5),(7,5)] [⟨"a",21,[4,2]⟩] == 58 && most [] [] == 0
#guard !(⟨"a",20,[4,3]⟩ : Limit).holds [5,1] && (⟨"a",20,[4,3]⟩ : Limit).holds [2,4]
example (a b : Nat) (ha : a ≤ 5) (hb : b ≤ 5) (h : 4*a+3*b ≤ 20) : 10*a + 7*b ≤ most [(10,5),(7,5)] [⟨"a",20,[4,3]⟩] := by
  have := most_sound [(10,5),(7,5)] [⟨"a",20,[4,3]⟩] [a,b] rfl (by simp [ha,hb]) (by simp [Limit.holds,dot]; omega)
  simpa [dot] using this

/-! ## Mistakes in the data -/

private def bad (w : Workshop) : List Issue := w.issues
#guard bad {base with stations := base.stations.drop 1,layout := line [[1],[2],[3],[4]]} == [.noSource "cut root",.noSource "root"]
#guard bad {base with steps := [{cut with inputs := []}]} == [.badStep "cut"]
#guard bad {base with steps := [{cut with inputs := [("cut root",1)]}]} == [.noSource "cut root"]
#guard bad {base with steps := [cut,{cut with name := "tear"}]} == [.twoSources "cut root"]
#guard bad {base with dishes := [{snack with returns := some "dish"}]} == [.noStack "dish"]
#guard bad {base with dishes := []} == [.badRules]
#guard bad {base with layout := {}} == [.badLayout]
#guard bad {base with starts := [5]} == [.badLayout]
#guard bad {base with layout := line [[0],[1],[],[3],[4]]} == [.outOfReach "shelf"]
#guard bad {base with stations := base.stations.map fun s => if s.use == .shelf then ⟨"belt",.belt "hatch" 9⟩ else s} == [.badBelt "belt"]
#guard (bad {base with stations := base.stations.take 3,layout := line [[0],[1],[2]]}) == [.noHatch,.noBin]
#guard ({base with layout := {}} : Workshop).engine.play one == {}

/-! ## Workers in a row of cells -/

-- Two workers cannot pass each other in a row of cells, so they lose time and change places.
private def both : Workshop := {base with starts := [0,4],time := 2000,stream := {every := 100,least := 2,most := 4}}
#guard let x := play both {workers := 2}; 0 < (x.workers.map (·.stuck)).sum && 0 < x.served.sum && 0 < x.jams.sum
#guard (jams [play both {workers := 2}] 1).length == 1 && jams [] == []
-- Without a change of places they stand still for the rest of the round.
#guard let x := play {both with squeeze := 5000} {workers := 2}; let y := play both {workers := 2}; x.served.sum < y.served.sum
-- A worker at the board cuts the row, and a worker at the end of the row does not.
#guard base.engine.pinches.any fun (_,c,at_,lost) => c == 1 && at_ == ["board"] && lost.contains "crate" && lost.contains "hatch"
#guard ({base with layout := line [[0],[4],[1],[2],[3]]} : Workshop).engine.pinches == []

/-! ## Roles -/

#guard splits ["a","b","c"] 2 == [[["a","b"],["c"]],[["a","c"],["b"]],[["a"],["b","c"]]]
#guard (splits (["a","b","c","d","e"]) 3).length == 25 && splits ["a"] 2 == [] && splits [] 0 == [[]]
-- A worker who only cuts serves nothing. A split of the roles does.
#guard (play both {workers := 1,roles := [["cut"]]}).served.sum == 0
#guard 0 < (play both {workers := 2,roles := [["cut"],["serve"]]}).served.sum
#guard (both.engine.bestSplit {workers := 2} 8).1.length == 2

/-! ## Food that burns, plates and washing -/

private def soup : Step := {name := "boil",at_ := "pot",inputs := [("root",2)],output := "soup",alone := 100,spoils := some 60,scrub := 30,vessel := some "bowl"}
private def wash : Step := {name := "wash",at_ := "sink",inputs := [("dirty",1)],output := "bowl",work := 20}
private def soupBar : Workshop := {base with
  stations := [⟨"crate",.crate "root"⟩,⟨"pot",.bench "pot"⟩,⟨"bowls",.stack "bowl" 1⟩,⟨"sink",.bench "sink"⟩,⟨"dirty",.stack "dirty" 0⟩,⟨"hatch",.hatch⟩,⟨"bin",.bin⟩]
  steps := [soup,wash],dishes := [{snack with item := "soup",returns := some "dirty"}],layout := line [[0],[1],[2],[3],[4],[4],[0]]
  time := 3000,stream := {every := 200,least := 1,most := 3}}
#guard soupBar.issues == []
-- One bowl serves many meals only because somebody washes it.
#guard let x := play soupBar; 3 < x.served.sum && x.served.sum ≤ (x.made.getD 1 0) + 1 && x.ruined.sum == 0
#guard let x := play {soupBar with dishes := [{snack with item := "soup"}]}; x.served.sum == 1
#guard soupBar.runs "soup" == [1,1] && soupBar.makes "soup" && !soupBar.makes "cake"
#guard soupBar.engine.limits 1 |>.any fun l => l.name == "bowl" && l.uses.all (100 ≤ ·)
-- A team that notices the soup too late ruins it.
#guard 0 < (((List.range 5).map fun s => (play soupBar {workers := 1,late := 400,early := 0} s).ruined.sum).sum)
#guard [1,2].all fun n => (soupBar.engine.rounds {workers := n,late := 100} 10).all fun x => (soupBar.engine.limits n).all (·.holds x.served.toList)

-- Every tick of every worker has one use, with weak teams and burned soup too.
#guard [1,2,3].all fun n => (soupBar.engine.rounds {workers := n,pause := 20,stray := 30,double := 30,late := 200} 10).all fun x =>
  x.workers.all fun t => t.work + t.haul + t.walk + t.stuck + t.idle == soupBar.time

-- Two workers behind an idle partner do not change places without end. A longer round always serves more meals, also in a team with errors.
#guard let team (seed workers squeeze : Nat) := let w := {base with squeeze,stream := {every := 200}}
    let c : Staff := {workers,pause := 20,stray := 35,double := 15,late := 30}
    (play {w with time := 4000} c seed).served.sum + 4 < (play {w with time := 12000} c seed).served.sum
  (List.range 60).all fun k => team k (3 + k % 2) (1 + k % 12)

/-! ## Parts of the floor without a way, shelves, belts and a bridge -/

/-- Six cells with a cut between the third and the fourth one. -/
private def cutRow : Array (Array (Nat × Bool)) := (row 6).zipIdx.map fun (l,c) => l.filter fun (q,_) => !((c == 2 && q == 3) || (c == 3 && q == 2))
private def split (shelf : List Nat) : Workshop := {base with
  time := 1500,starts := [0,5],stream := {every := 200,least := 1,most := 2}
  layout := {floors := #[{links := cutRow,touch := #[#[0],#[4],shelf.toArray,#[1,3],#[5]]}],spans := #[(0,0,#[])]}}
#guard (split [2,3]).issues == [] && (split [2,3]).lessons.contains "split floor"
-- Two workers pass the food over the shelf. One worker or a shelf on one side serves nothing.
#guard 0 < (play (split [2,3]) {workers := 2}).served.sum && (play (split [2,3])).served.sum == 0
#guard (play (split [2]) {workers := 2}).served.sum == 0
#guard 0 < (split [2,3]).engine.bound 2
private def belted (ticks : Nat) : Workshop := {split [3] with
  stations := base.stations ++ [⟨"belt",.belt "shelf" ticks⟩],layout := {floors := #[{links := cutRow,touch := #[#[0],#[4],#[3],#[1,3],#[5],#[2]]}],spans := #[(0,0,#[])]}}
#guard (belted 40).issues == [] && 0 < (play (belted 40) {workers := 2}).served.sum && (play (belted 1500) {workers := 2}).served.sum == 0
-- A bridge is there in the first 400 of each 800 ticks. A worker on the open cell falls and comes back.
private def bridge (falls : Bool) : Workshop := {base with
  time := 3200,starts := [0,4],stream := {every := 200,least := 2,most := 4}
  layout := {
    floors := #[{links := row 5,touch := #[#[0],#[1],#[3],#[4],#[4]]},
      {links := (row 5).mapIdx fun c l => if c == 2 then #[] else l.filter (·.1 != 2),touch := #[#[0],#[1],#[3],#[4],#[4]]}],
    spans := (Array.range 8).map fun k => (400*k,k % 2,(Array.range 5).map fun c => if k % 2 == 1 && c == 2 then (if falls then none else some 1) else some c)}}
#guard (bridge true).issues == [] && (bridge true).lessons.contains "changing floor" && !(bridge true).still.lessons.contains "changing floor"
#guard let x := play (bridge true) {workers := 1}; let y := play (bridge true).still {workers := 1}; 0 < x.served.sum && x.served.sum < y.served.sum
#guard (((List.range 8).map fun s => (play (bridge true) {workers := 2,pause := 30} s).falls).sum != 0) &&
  ((List.range 8).all fun s => (play (bridge false) {workers := 2,pause := 30} s).falls == 0)

/-! ## Orders -/

private def menu (bag : Bool) : Workshop := {base with dishes := [snack,{snack with item := "root",price := 30}],stream := {every := 100,bag}}
#guard drought [0,1,1,1,0] 0 == 3 && drought [0,1,1] 0 == 2 && drought [] 0 == 0 && drought [1] 0 == 1
-- With a bag of two dishes no dish waits longer than two orders, and each pair of orders has the same price.
#guard (menu true).longestDrought 40 (List.range 50) == 2 && 4 < (menu false).longestDrought 40 (List.range 50)
#guard (menu true).spread 10 (List.range 50) == (200,200) && let (a,b) := (menu false).spread 10 (List.range 50); a < 200 && 200 < b
#guard ((menu true).draws 7 3).size == 7
#guard (List.range 20).all fun s => ((Lab.Dice.ofSeed s).shuffle #[1,2,3,4]).1.toList.mergeSort == [1,2,3,4]
-- An expired order costs the fine.
#guard (play {base with stream := {every := 50,least := 0,most := 5,fine := 7},dishes := [{snack with patience := 20}]} {workers := 0}).score == -21

/-! ## Stars and sizes -/

#guard starsFor [10,20,30] 20 == 2 && starsFor [10,20,30] 9 == 0 && starsFor [] 100 == 0
private def result (score : Int) : Round := {score}
private def ten : List Round := (List.range 100).map fun (k : Nat) => result k
#guard fitStars [(ten,80),(ten,10)] == [20,90] && fitStars [([],50)] == [0]
#guard starMisses [50] [("a",ten)] [⟨"a",1,⟨2/5,3/5⟩⟩] == []
#guard starMisses [50] [("a",ten)] [⟨"a",1,⟨4/5,1⟩⟩,⟨"b",1,⟨0,1⟩⟩] |>.map (·.2) |> (· == [(50,.below),(0,.unsure)])
#guard useless [100,180,185,250] (1/10) == [3] && useless [] 1 == [] && useless [5] 1 == []
-- Teams that never score, or no rounds: no further worker helps.
#guard useless [0,0,0] (1/10) == [2,3] && useless [-10,-10,5] (1/10) == [2]
#guard meanScore ten == 99/2 && meanScore [] == 0
#guard (both.engine.whatIf ["board","crate"] {workers := 3} 4).length == 2
#guard let l := [play both {workers := 2}]; (both.engine.idle l 2).length == 2 && (both.engine.load l).all fun (_,full,run) => run ≤ full && full ≤ 1

/-! ## Lessons -/

#guard base.lessons == ["board"] && soupBar.lessons == ["pot","washing","food burns"]
#guard fresh [("a",base),("b",soupBar)] == [("a",["board"]),("b",["pot","washing","food burns"])]
#guard crowdedLessons [("a",base),("b",soupBar)] == ["b"] && crowdedLessons [("a",base),("b",base)] == ["b"] && crowdedLessons [("a",base),("b",soupBar)] 3 == []

end GamelibTest.Workshop
