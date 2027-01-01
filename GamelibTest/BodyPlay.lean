import Gamelib.Interaction.BodyPlay

open Gamelib Gamelib.BodyPlay

namespace BodyPlayTest

/-! ## Body and reach -/
def body : Body := {name := "standing"}
def chair : Body := {body with seat := some 450}
#guard (body.eye,body.shoulder,body.arm) == (1591,1390,656)
#guard (chair.eye,chair.shoulder,chair.arm) == (1225,1024,656)
#guard body.spot {side := 500,up := 500,ahead := 700} == ⟨328,1718,459⟩
-- A player who cannot lift the arms gets the place at the shoulder.
#guard ({body with raise := 0} : Body).spot {side := 500,up := 500,ahead := 700} == ⟨328,1390,459⟩
#guard body.zone .right ⟨219,1390,492⟩ == .easy
#guard body.zone .right ⟨219,1390,493⟩ == .stretched
#guard body.zone .right ⟨219,1390,657⟩ == .out
#guard body.zone .right ⟨-300,1390,100⟩ == .out
#guard body.zone .left ⟨-300,1390,100⟩ == .easy
#guard ({body with hands := [.right]} : Body).zone .left ⟨-300,1390,100⟩ == .out
#guard body.hold .right ⟨219,1390,2000⟩ ⟨0,0,0⟩ == ⟨219,1390,656⟩

/-! ## Motion -/
#guard needs 4000 40000 400 == 200
#guard needs 1000 10000 1000 == 1100
#guard needs 0 10 10 == 1000000
#guard glide 1000 10000 20 ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨500,0,0⟩ == (⟨4,0,0⟩,⟨200,0,0⟩)
#guard (Nat.fold 200 (fun _ _ (p,v) => glide 1000 10000 20 p v ⟨500,0,0⟩) ((⟨0,0,0⟩,⟨0,0,0⟩) : Vec3 × Vec3)).1 == ⟨500,0,0⟩
-- Less time gives a larger error.
def person : Skill := {name := "person",beat := 40}
#guard person.spread 500 200 > person.spread 500 400
#guard person.spread 500 5000 == person.steady
#guard near ⟨0,3,5⟩ ⟨0,0,0⟩ ⟨0,0,10⟩ 3 && !near ⟨0,3,5⟩ ⟨0,0,0⟩ ⟨0,0,10⟩ 2 && !near ⟨0,0,14⟩ ⟨0,0,0⟩ ⟨0,0,10⟩ 3
#guard along ⟨10,0,0⟩ ⟨5,0,0⟩ 1000 && !along ⟨10,0,0⟩ ⟨0,5,0⟩ 1 && !along ⟨0,0,0⟩ ⟨0,5,0⟩ (-1000)

/-! ## Ways and eyes -/
def u : Unease := {}
#guard u.points 90 {ms := 1000,seen := 1000,felt := 1000} == 0
#guard u.points 90 {ms := 1000,seen := 1000} == 5000
#guard u.points 90 {ms := 1000,seen := 1000,hidden := 1000} == 2000
#guard u.points 60 {ms := 1000,seen := 1000} > u.points 90 {ms := 1000,seen := 1000}
#guard (journey u 90 1000 (Leg.moments ⟨3000,90⟩ (.blink 1500 400) (.snap 45 200))) == (1200,0,0)
#guard (journey u 90 1000 (Leg.moments ⟨3000,0⟩ (.drive 1000) .body)).2.1 > (journey u 90 1000 (Leg.moments ⟨3000,0⟩ (.drive 1000 800) .body)).2.1
#guard ({} : Optics).issues [⟨"near",⟨0,0,400⟩,0⟩,⟨"far",⟨0,0,9000⟩,40⟩,⟨"high",⟨0,2000,2000⟩,0⟩,⟨"good",⟨0,0,2000⟩,40⟩] == [.near "near" 1834,.small "far" 15,.neck "high"]

/-! ## Discomfort over a session -/
def c : Comfort := {}
def ride : Scene := {name := "ride",seconds := 1200,speed := 1600,push := 300,turn := 90,moves := 500}
def pause : Scene := {name := "rest",seconds := 300,rest := true}
def people : List Feeler := [{name := "firm",tender := 400},{name := "middle"},{name := "tender",tender := 2000},{name := "very",tender := 4000}]
def very : Feeler := {name := "very",tender := 4000}
-- Each part of the movement adds to the conflict. A narrow field and a cabin take from it, and a late picture adds.
#guard [{ride with speed := 3000},{ride with push := 900},{ride with turn := 180},{ride with sway := 500},{ride with snaps := 30},{ride with moves := 800},{ride with field := 130},
  {ride with frame := 20000}].all
  (c.conflict ride < c.conflict ·)
#guard [{ride with field := 50},{ride with cabin := true},{ride with speed := 0},{ride with moves := 100}].all (c.conflict · < c.conflict ride)
#guard c.conflict {ride with field := 200} == c.conflict {ride with field := 140} && c.conflict {ride with rest := true} == 0
example (s : Scene) (h : s.rest = true) : c.conflict s = 0 := c.conflict_rest s h
-- More sensitive people stop earlier, and the firm one does not stop.
#guard people.map (fun p => (c.stops p [ride]).map (·.1)) == [none,none,none,some 479]
#guard people.map (fun p => c.due p [ride]) == [none,none,some 479,some 113]
#guard (people.map (c.peak · [ride])).Pairwise (· < ·)
-- It builds up with time and fades in a rest.
#guard c.peak very [{ride with seconds := 60}] < c.peak very [{ride with seconds := 600}]
#guard let l := (c.session people[1]! [ride,pause]).1; (l.map (·.after)).Pairwise (· > ·) && (l.map (·.start)) == [0,1200]
example (s : Scene) (x : Comfort.Load) (h : s.rest = true) : (c.second 0 s x).quick ≤ x.quick := (c.second_rest s x h).1
-- People who got used to it feel less, but never less than the limit says.
#guard c.peak {very with before := 3} [ride] < c.peak very [ride] && c.tender {very with before := 50} == 2000
-- The audit: who stops, when a break is due, a break that is too short and a long way home.
def kinds_ (l : List Scene) (p : List Feeler := people) : List String := (c.concerns p l).map (·.kind) |>.eraseDups
#guard kinds_ [ride,pause] [very] == ["stop","due","short"] && kinds_ [{ride with seconds := 60},pause] == []
#guard c.concerns [people[2]!] [ride] == [.due "tender" "ride" 479 none]
#guard kinds_ [{ride with speed := 0,push := 0,turn := 0,seconds := 1801}] == ["long"] && kinds_ [{ride with seconds := 30,frame := 20000}] == ["frame"]
#guard kinds_ [{pause with rest := false,seconds := 1800,reads := 1000,text := 400}] == ["eyes"] && kinds_ [{pause with rest := false,seconds := 1800,reads := 1000}] == []
#guard (c.concerns [very] [ride] {tail := 60}).any (·.kind == "tail") && !(c.concerns [very] [{ride with seconds := 20}] {tail := 60}).any (·.kind == "tail")
-- Which option helps most. Each one helps here.
#guard (c.helps people[2]! [ride] [.calm,.edge 60,.snap 30,.cabin,.blink]).map (·.1) ==
  ["turn by jumps of 30 degrees","dark edge, 60 degrees stay","a fixed frame around the view","jump from place to place","steady speed and a still view"]
#guard (c.helps people[2]! [ride] [.calm,.edge 60,.snap 30,.cabin,.blink]).all fun (_,old,new,_) => new < old
-- A measured time gives the sensitivity: with it the person stops in time, and with a little less it does not.
#guard (c.fitted {name := "test"} ride 600).any fun n =>
  (c.stops {name := "test",tender := n} [{ride with seconds := 600}]).isSome && (c.stops {name := "test",tender := n-10} [{ride with seconds := 600}]).isNone
#guard c.fitted {name := "test"} pause 600 == none
#guard ({nausea := 2,oculomotor := 3,disorientation := 1} : SicknessScore).scores == (1908,2274,1392,2244)

end BodyPlayTest
