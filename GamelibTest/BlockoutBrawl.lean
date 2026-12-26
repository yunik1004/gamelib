import Gamelib.Space.Blockout.Brawl

/-! Test areas, the ground from above, pits, pushes, dashes, waves, traps, curses and the checks of a room. -/

namespace GamelibTest.BlockoutBrawl
open Gamelib Blockout Brawl
open Solid (slab)

private def near (a b : Float) (e : Float := 0.01) : Bool := (a-b).abs ≤ e

/-! ## Areas. The body has a radius of 0.5 meters. -/

private def hits (a : Area) (p : Vec) : Bool := a.covers {} ⟨5,0,0⟩ p 0.5
#guard hits (.arc 2 90) ⟨2.5,0,0⟩ && !hits (.arc 2 90) ⟨2.6,0,0⟩
#guard hits (.arc 2 90) ⟨1.4,1.39,0⟩ && !hits (.arc 2 90) ⟨1.4,1.5,0⟩ && !hits (.arc 2 90) ⟨-1,0,0⟩
-- A body that touches the fighter is inside each arc.
#guard hits (.arc 2 90) ⟨-0.4,0,0⟩
#guard hits (.ring 2) ⟨-2.5,0,0⟩ && !hits (.ring 2) ⟨-2.6,0,0⟩
#guard hits (.blast 9 1) ⟨6.5,0,0⟩ && !hits (.blast 9 1) ⟨1,0,0⟩
#guard hits (.line 4 1) ⟨4,1,0⟩ && !hits (.line 4 1) ⟨4,1.1,0⟩ && !hits (.line 4 1) ⟨4.6,0,0⟩ && !hits (.line 4 1) ⟨-0.6,0,0⟩
-- Missiles hit by contact and not by their area. A height does not count.
#guard !hits (.shot 9 9) ⟨1,0,0⟩ && hits (.ring 2) ⟨1,0,50⟩

/-! ## Ground: two islands with a pit of three meters, and a post on the first one -/

private def yard (gap : Float := 3) : Blockout := {solids := #[slab "west" 0 8 0 8,slab "east" (8+gap) 16 0 8,slab "post" 3 5 3 5 0 3,
  slab "wall w" (-1) 0 (-1) 9 (-1) 4,slab "wall e" 16 17 (-1) 9 (-1) 4,slab "wall s" 0 16 (-1) 0 (-1) 4,slab "wall n" 0 16 8 9 (-1) 4]}
private def ground (gap : Float := 3) : Ground := survey (yard gap) [⟨2,1,0⟩,⟨13,4,0⟩]
private def g : Ground := ground

#guard g.floor ⟨2,1,0⟩ && g.floor ⟨13,4,0⟩ && g.pit ⟨9.5,4,0⟩ && !g.floor ⟨4,4,0⟩ && g.wall ⟨4,4,0⟩ && !g.pit ⟨4,4,0⟩
-- Everything outside the room is a wall.
#guard g.wall ⟨-90,0,0⟩ && !g.floor ⟨90,90,0⟩ && !g.sees ⟨2,1,0⟩ ⟨90,90,0⟩
#guard !g.sees ⟨2,4,0⟩ ⟨6,4,0⟩ && g.sees ⟨2,1,0⟩ ⟨13,1,0⟩
-- A line of sight has no direction.
#guard (List.range g.size).all fun a => g.sees (g.middle a) ⟨6,4,0⟩ == g.sees ⟨6,4,0⟩ (g.middle a)
#guard 0 < g.cover ⟨2,4,0⟩ && ({} : Ground).cover {} == 0
-- Nobody walks over the pit. A walk around the post takes several steps and ends.
#guard (g.next? ⟨6,4,0⟩ ⟨13,4,0⟩).isNone && (g.next? ⟨2,1,0⟩ ⟨2,1,0⟩).isNone
private def steps (g : Ground) (goal : Vec) : Nat → Vec → Nat
  | 0,_ => 0
  | n+1,p => match g.next? p goal with | some q => 1 + steps g goal n q | none => 0
#guard steps g ⟨6,4,0⟩ 50 ⟨2,4,0⟩ == 8
-- A gap of one meter is too narrow for this model. It is no pit, and people walk across.
#guard ((ground 1).next? ⟨6,4,0⟩ ⟨13,4,0⟩).isSome

-- A walk stops at the edge, a dash crosses the pit, and a dash that is too short stays on this side.
#guard near (g.slide ⟨6,1,0⟩ ⟨1,0,0⟩ 9).x 8 0.51
#guard (g.leap ⟨7,1,0⟩ ⟨1,0,0⟩ 5).x == 12 && (g.leap ⟨7,1,0⟩ ⟨1,0,0⟩ 3).x < 8.6
#guard (g.leap ⟨2,4,0⟩ ⟨1,0,0⟩ 5).x < 3
#guard (g.leap ⟨2,4,0⟩ {} 5).x == 2
-- A push into the pit, against the post and over free floor.
#guard let (p,wall,pit) := g.shove ⟨7,1,0⟩ ⟨1,0,0⟩ 3; p.x < 8.6 && !wall && pit
#guard let (p,wall,pit) := g.shove ⟨2,4,0⟩ ⟨1,0,0⟩ 3; p.x < 3 && wall && !pit
#guard g.shove ⟨2,1,0⟩ ⟨1,0,0⟩ 2 == (⟨4,1,0⟩,false,false)
#guard (survey (yard) []).size == 0

/-! ## Fights -/

private def cut : Strike := {name := "cut",area := .arc 2 120,damage := 20,windup := 0.15,recover := 0.2}
private def hero : Hero := {strikes := [cut]}
private def bite : Strike := {name := "bite",area := .arc 1.8 90,damage := 10,windup := 0.6,recover := 0.6,every := 1.4}
private def dog : Enemy := {name := "dog",health := 60,strikes := [bite]}
private def room (waves : List Wave) : Brawl := {name := "yard",level := yard,start := ⟨2,1,0⟩,waves,scatter := 0}
private def one (e : Enemy) (p : Vec := ⟨6,1,0⟩) : Brawl := room [{foes := [(e,p)]}]
private def play (b : Brawl) (h : Hero := hero) (p : Pilot := {}) (seed : Nat := 1) : Fight := b.fight g h p (.ofSeed seed)
private def total (l : List (String × Float)) : Float := (l.map (·.2)).sum

#guard (play (one dog)).won && (play (one dog)).kills == 1 && near (total (play (one dog)).dealt) 60
-- The same dice give the same fight.
#guard (play (one dog) (seed := 7)).time == (play (one dog) (seed := 7)).time
-- A hero without an enemy wins at once, and a hero who cannot win loses at the end of the time.
#guard (play (room [])).won && (play (room [])).time == 0
#guard let f := play {one dog with time := 5} {hero with strikes := []} {notice := 100}; !f.won && f.time == 5
#guard let f := play (one {dog with strikes := [{bite with damage := 500}]}) hero {notice := 0}; !f.won && f.health == 0 && f.time < 10
-- The fight starts with the given health, but not with more than the full health.
#guard ((one dog).fight g {hero with strikes := []} {notice := 0} (.ofSeed 1) 5).time < (play (one dog) {hero with strikes := []} {notice := 0}).time
#guard ((one dog).fight g hero {notice := 100} (.ofSeed 1) 900).health ≤ 100

-- A player who sees the attacks loses less, and a warning shorter than the reaction helps nobody.
private def brute : Enemy := {dog with health := 600,steady := true}
private def loss (p : Pilot) (h : Hero := hero) (e : Enemy := brute) : Float :=
  ((List.range 20).map fun k => total (play (one e) {h with health := 5000} p k).lost).sum
#guard loss {notice := 100} < 0.2*loss {notice := 0}
#guard loss {notice := 100,react := 0.7} == loss {notice := 0}
-- A dash that is not safe and goes nowhere is no help.
private def pounce : Enemy := {brute with strikes := [{bite with name := "slam",area := .ring 4,windup := 0.5}]}
#guard loss {notice := 100} hero pounce < 0.5*loss {notice := 100} {hero with dash := {charges := 0}} pounce
-- The dash cannot leave this area, but its safe time covers the hit.
#guard 0 < (play (one {pounce with strikes := [{bite with area := .ring 30}]}) {hero with health := 5000} {notice := 100}).dodged
#guard near (loss {notice := 0} {hero with armor := 0.5}) (0.5*loss {notice := 0}) 1

-- One defeat takes one entry of `revive`.
#guard let f := play (one {dog with strikes := [{bite with damage := 500}]}) {hero with strikes := [],revive := [30,30]} {notice := 0}; f.revive == []
#guard (play (one dog) {hero with revive := [30]}).revive == [30]

-- A push over the edge counts as a fall. A steady enemy and an enemy with a shell stay.
private def shove : Strike := {cut with name := "shove",push := 4}
private def edge (e : Enemy) : Brawl := one e ⟨7,1,0⟩
#guard 0 < (play (edge {dog with speed := 0.1}) {hero with strikes := [shove]}).falls
#guard (play (edge {dog with speed := 0.1}) hero).falls == 0
#guard (play (edge {dog with speed := 0.1,steady := true}) {hero with strikes := [shove]}).falls == 0
#guard (play (edge {dog with speed := 0.1,shell := 60}) {hero with strikes := [shove]}).falls ≤ (play (edge {dog with speed := 0.1}) {hero with strikes := [shove]}).falls
-- Without the pit there is no fall.
#guard ((edge {dog with speed := 0.1}).fight (ground 1) {hero with strikes := [shove]}).falls == 0

-- The second wave starts when at most `after` enemies are left.
private def two (after : Nat) : Brawl := room [{foes := [(dog,⟨6,1,0⟩),(dog,⟨6,6,0⟩)]},{foes := [(dog,⟨2,6,0⟩)],after}]
#guard (play (two 0)).kills == 3 && (play (two 1)).kills == 3
#guard (play (two 2) {hero with health := 5000}).time < (play (two 0) {hero with health := 5000}).time

-- An enemy behind the pit: a hero with a long dash reaches it, and a hero without a dash or a missile never does.
#guard (play (one {dog with speed := 1} ⟨12,1,0⟩) {hero with dash := {length := 6}}).won
#guard !(play {one {dog with speed := 1} ⟨12,1,0⟩ with time := 20} {hero with dash := {charges := 0}}).won
-- The strike of a dash also hits when the dash crosses a pit.
#guard 0 < total (play {one {dog with speed := 0.1} ⟨12,1,0⟩ with time := 4} {hero with strikes := [],dash := {length := 6,strike := some {cut with area := .line 12 1}}} {notice := 0}).dealt
private def bolt : Strike := {name := "bolt",area := .shot 14 12,damage := 20,windup := 0.2,recover := 0.3}
#guard (play (one {dog with speed := 1} ⟨12,1,0⟩) {hero with strikes := [bolt],dash := {charges := 0}}).won

-- Traps hurt everybody.
private def spikes : Trap := {name := "spikes",zone := ⟨⟨4,4,0⟩,⟨20,20,1⟩⟩,damage := 1000,every := 3,first := 3}
#guard let f := play {one brute ⟨7,6,0⟩ with traps := [spikes]} {hero with health := 5000}; f.won && f.time < 4 && near (total f.lost) 1000 100

-- Burns kill, a softer target takes more, and a bonus needs its curse.
private def fire : Curse := {name := "fire",lasts := 5,most := 3,burn := 10}
#guard (play (one dog) {hero with strikes := [{cut with curses := [fire]}]}).dealt.any (·.1 == "curses")
private def speed (s : Strike) : Float := (play (one {brute with strikes := [{bite with damage := 0}]}) {hero with strikes := [s]}).time
#guard speed {cut with curses := [{name := "soft",soft := 0.5}]} < 0.8*speed cut
#guard speed {cut with against := [("fire",3)]} == speed cut
#guard speed {cut with curses := [{fire with burn := 0}],against := [("fire",3)]} < 0.5*speed cut
#guard speed {cut with crit := 100} < 0.5*speed cut
-- A chain needs a second enemy.
#guard speed {cut with chain := 2} == speed cut
#guard (play (room [{foes := [(dog,⟨6,1,0⟩),(dog,⟨7,3,0⟩)]}]) {hero with health := 5000,strikes := [{cut with chain := 1}]}).time <
  (play (room [{foes := [(dog,⟨6,1,0⟩),(dog,⟨7,3,0⟩)]}]) {hero with health := 5000}).time
-- The phase below half of the health has another attack.
private def boss : Enemy := {brute with phases := [(0.5,[{bite with name := "rage"}])]}
#guard let f := play (one boss) {hero with health := 5000} {notice := 0}; f.lost.any (·.1 == "dog: bite") && f.lost.any (·.1 == "dog: rage")

/-! ## Scale, slack and issues -/

#guard let e := boss.scale 2 3; e.health == 1200 && e.strikes.all (·.damage == 30) && e.phases.all fun p => p.2.all (·.damage == 30)
#guard ((one dog).scale 1 1).waves.map (·.foes.map (·.1)) == [[dog]]
-- The way out of a ring of two meters needs 2.35 meters. At five meters per second this takes 0.47 seconds.
#guard (Strike.slack {bite with area := .ring 2,windup := 0.8} 5 0.3).any (near · 0.03)
#guard (Strike.slack {bite with area := .ring 2,windup := 0.7} 5 0.3).any (· < 0)
-- The aim of a blast follows until the lock, so an early warning does not help.
#guard (Strike.slack {bite with area := .blast 9 2,windup := 3,locks := 0.3} 5 0.3).any (· < 0)
#guard (bolt.slack 5 0.3).isNone

private def issuesOf (b : Brawl) : List Brawl.Issue := b.issues g
#guard issuesOf (one dog) == []
#guard issuesOf {one dog with start := ⟨4,4,0⟩} |>.contains .noStart
#guard issuesOf (room []) == [.noWave]
#guard issuesOf (one dog ⟨9.5,4,0⟩) == [.noFloor "dog"]
-- The ground of another room can miss an island.
#guard (one dog ⟨13,4,0⟩).issues (one dog).ground == [.noFloor "dog"] && (one dog ⟨13,4,0⟩).issues (one dog ⟨13,4,0⟩).ground == [.noWay "dog"]
-- A dog behind the pit has no way, but an archer needs none.
#guard issuesOf (one dog ⟨13,4,0⟩) == [.noWay "dog"] && issuesOf (one {dog with strikes := [bolt,{bolt with windup := 0.4}]} ⟨13,4,0⟩) == [.sudden "dog" "bolt"]
#guard issuesOf (one dog ⟨4,1,0⟩) == [.close "dog"]
#guard issuesOf {one dog with traps := [{spikes with warn := 0.1}]} == [.trap "spikes"]
#guard issuesOf (one {dog with strikes := []}) == [.noWay "dog",.invalid "dog"] || issuesOf (one {dog with strikes := []}) == [.invalid "dog"]

end GamelibTest.BlockoutBrawl
