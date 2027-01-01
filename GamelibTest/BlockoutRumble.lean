import Gamelib.Space.Blockout.Rumble.Contest

/-! Test pushes, knockouts, grabs, throws, dangers, teams, items and the reasons to leave in small arenas with one or two fighters. -/

namespace GamelibTest.BlockoutRumble
open Gamelib Blockout Rumble
open Solid (box)

private def near (a b : Float) (e : Float := 0.01) : Bool := (a-b).abs ≤ e

/-! ## Numbers without a round -/

private def shove : Blow := {name := "shove", reach := 1, daze := 0, push := 600, windup := 0.3, effort := 10}
#guard shove.speed 60 == 10 && shove.speed 600 == 1
-- Half of the mass doubles the speed. The way grows faster than the speed.
#guard 2*shove.shoves {mass := 120} < shove.shoves {mass := 60} && shove.shoves {} < shove.shoves {} (grip := 0.1)
#guard near ({shove with push := 0}.shoves {}) 0
#guard ({} : Grip).throw 80 80 == 5 && ({} : Grip).throw 80 10 == 9 && ({} : Grip).throw 80 80 false == 2.5
#guard ({} : Sleep).lasts 0 == 4 && ({} : Sleep).lasts 4 == 8 && ({} : Sleep).lasts 99 == 8
-- A blow that takes exactly half of the wits needs two hits.
#guard ({shove with daze := 50}.toSleep 100).1 == 2 && ({shove with daze := 49}.toSleep 100).1 == 3 && (shove.toSleep 100).1 == 0
private def frost : Storm := {ends := [{}], wide := 10, narrow := 2, first := 10, last := 20}
#guard frost.radius 10 == 10 && frost.radius 15 == 6 && frost.radius 20 == 2 && frost.radius 99 == 2
private def gust : Gust := {drift := ⟨3,0,0⟩, first := 2, every := 10, lasts := 3}
#guard !gust.blows 1.9 && gust.blows 2 && gust.blows 4.9 && !gust.blows 5.1 && gust.blows 12.1

/-! ## One attacker and a doll that stands still -/

/-- A doll in seat 1 never decides. -/
private def still : Pilot := {delay := 1000}
private def exact_ : Pilot := {delay := 0.1, aim := 0, grab := 0}
private def body (blows : List Blow) (mass : Float := 60) : Brawler := {name := "x", body := {mass}, blows}
private def floor_ (half : Float := 10) (more : Array Solid := #[]) : Blockout := {solids := #[box "floor" ⟨0,0,-0.5⟩ ⟨2*half,2*half,1⟩] ++ more, tick := 0.05}
/-- The doll stands `gap` meters before the east edge, and the attacker stands west of it. -/
private def duel (gap : Float) (blow : Blow) (mass : Float := 60) (pilot : Pilot := exact_) (time : Float := 8) (sleep : Sleep := {}) : Round :=
  let a : Rumble := {name := "duel", level := floor_, starts := #[⟨10-gap-2,0,0⟩,⟨10-gap,0,0⟩], time, scatter := 0, sleep}
  a.round a.stage #[{fighter := {body [blow] with energy := blow.effort, breath := 0}, pilot},{fighter := body [blow] mass, pilot := still}]
#guard let r := duel 1 shove; r.won == some 100 && r.out.map (·.2.2) == [.beaten 0] && r.hits.length == 1 && !r.stalled
-- The same push does not move a body of ten times the mass over the edge, and a doll in the middle stays too.
#guard let r := duel 1 shove 600; r.stalled && r.won == none && r.out.isEmpty && r.hits.length == 1
#guard (duel 9 shove).stalled
-- The estimate of the way agrees with the simulation: the doll falls at 55 percent of it and stays at 90 percent.
#guard [300,450,600].all fun push =>
  let b := {shove with push}; let way := b.shoves {}
  !(duel (0.55*way) b).stalled && (duel (0.9*way) b).stalled

/-! ## Knockouts and throws -/

private def club : Blow := {name := "club", daze := 100, push := 0, effort := 0, stagger := 0}
private def carrier : Pilot := {exact_ with finish := 100}
#guard let r := duel 5 club (pilot := {exact_ with finish := 0}) (time := 5); r.naps.length == 1 && r.stalled && r.naps.all fun n => n.who == 1 && n.by_ == some 0 && near (n.until_-n.from_) 4
-- One daze less leaves the doll awake.
#guard (duel 5 {club with daze := 99, recover := 9} (time := 5)).naps.isEmpty
-- The attacker lifts the sleeping doll, walks to the edge and throws it.
#guard let r := duel 4 club (pilot := carrier) (time := 12); r.won == some 100 && 0 < r.grabs && 0 < r.throws && r.out.map (·.2.2) == [.beaten 0]
-- The doll is heavy, because the attacker would push a light one to the edge by walking. A shield longer than the round leaves the second knockout out. Without a shield the knockouts form a chain.
private def nights (shield : Float) : Round := duel 5 club 600 (pilot := {exact_ with finish := 0}) (time := 20) (sleep := {base := 2, more := 0, wake := 0.5, shield})
#guard (nights 30).naps.length == 1 && (nights 30).chain == 1 && 4 ≤ (nights 0).chain
#guard (nights 0).chain (within := 0) == 1
-- Somebody who is awake breaks free if no edge is near.
private def hug : Rumble := {name := "hug", level := floor_ 30, starts := #[⟨0,0,0⟩,⟨1.2,0,0⟩], time := 12, scatter := 0}
#guard let r := (List.range 6).map fun s => hug.round hug.stage #[{fighter := body [club], pilot := {exact_ with grab := 100}},{fighter := body [club], pilot := still}] (.ofSeed s)
  0 < (r.map (·.freed)).sum && 0 < (r.map (·.throws)).sum

/-! ## Reasons to leave -/

private def doll : Seat := {fighter := body [], pilot := still}
/-- Two dolls. The first one stands in the danger. -/
private def alone (level : Blockout) (storm : Option Storm := none) (gusts : List Gust := []) (mass : Float := 60) (time : Float := 20) : Round :=
  -- Seat 0 decides once at the start and then stands, because it wants to stay in the middle of the starts.
  let a : Rumble := {name := "alone", level, starts := #[⟨-6,5,0⟩,⟨6,0,0⟩,⟨-6,0,0⟩], storm, gusts, time, scatter := 0}
  a.round a.stage #[doll,doll,{fighter := body [] mass, pilot := still}]
private def left (r : Round) (i : Nat) : Option (Float × Rumble.Exit) := (r.out.find? (·.1 == i)).map (·.2)
#guard (alone (floor_)).stalled
-- A train pushes the doll from the floor.
private def train : Solid := {box "train" ⟨-40,0,1.1⟩ ⟨6,2,2⟩ with
  drive := .path #[{},⟨80,0,0⟩] 12
  hurts := true}
#guard (left (alone (floor_ 10 #[train])) 2).any fun (t,x) => t < 8 && x == .danger
-- The floor under a doll disappears.
private def raft (gone : Option Float) : Blockout := {tick := 0.05, solids := #[{box "west" ⟨-5,0,-0.5⟩ ⟨9,20,1⟩ with gone},box "east" ⟨5,0,-0.5⟩ ⟨9,20,1⟩]}
#guard let r := alone (raft (some 5)); r.won == some 101 && (left r 2).any fun (t,x) => 5 < t && t < 7 && x == .danger
#guard (alone (raft none)).stalled
-- The storm takes everybody outside after the listed time.
#guard let r := alone (floor_) (some {ends := [⟨6,0,0⟩], wide := 8, narrow := 1, first := 1, last := 3, bear := 2}); r.won == some 101 && (left r 2).any fun (t,x) => near t 2 0.2 && x == .danger
-- Wind carries a doll away. A doll of six times the mass stays.
private def west : Gust := {drift := ⟨-3,0,0⟩, first := 1, every := 100, lasts := 3}
#guard (left (alone (floor_) (gusts := [west])) 2).any fun (_,x) => x == .danger
#guard (left (alone (floor_) (gusts := [west]) (mass := 360)) 2).isNone
-- A careless fighter runs into a gap on the way to the doll. A careful one stops.
private def gap (care : Nat) : Round :=
  let a : Rumble := {name := "gap", level := {tick := 0.05, solids := #[box "west" ⟨-7,0,-0.5⟩ ⟨8,3,1⟩,box "east" ⟨7,0,-0.5⟩ ⟨8,3,1⟩]}, starts := #[⟨-7,0,0⟩,⟨7,0,0⟩], scatter := 0, time := 15}
  a.round a.stage #[{fighter := body [club], pilot := {exact_ with care}},doll]
#guard (gap 0).out.map (·.2.2) == [.slip] && (gap 100).stalled

/-! ## Weapons -/

private def armory (uses : Nat) : Round :=
  let w : Weapon := {name := "bat", blow := {club with name := "bat", daze := 10}, uses}
  let a : Rumble := {name := "armory", level := floor_, starts := #[⟨-6,0,0⟩,⟨4,0,0⟩], drops := [{weapon := w, at_ := ⟨-3,0,0⟩, first := 0, every := 100}], scatter := 0, time := 25}
  a.round a.stage #[{fighter := body [{club with daze := 1}], pilot := {exact_ with finish := 0}},doll]
-- The weapon breaks after its hits, and then the fighter uses the own blow.
#guard let r := armory 3; r.pickups.map (fun p => (p.weapon,p.who,p.hits)) == [("bat",0,3)] && 3 < r.hits.length
#guard yields [armory 3,armory 2] == [{weapon := "bat", owners := 2, hits := 5}] && Yield.worth {weapon := "bat", owners := 4, naps := 1, outs := 2} == 3/4

-- A solid that puts the owner to sleep makes the weapon fall too, and an opponent who stands near takes it.
private def stolen : Round :=
  let bar : Solid := {box "bar" ⟨-6,0,1⟩ ⟨1,1,1.6⟩ with drive := .path #[{},⟨6,0,0⟩] 4, hurts := true}
  let a : Rumble := {name := "stolen", level := floor_ 10 #[bar], starts := #[⟨0,0,0⟩,⟨7,3,0⟩], crush := 1000, scatter := 0, time := 12
                     drops := [{weapon := {name := "bat", blow := club, uses := 3}, at_ := {}, first := 0, every := 100}]}
  a.round a.stage #[doll,{fighter := body [], pilot := {exact_ with finish := 0}}]
#guard stolen.pickups.map (·.who) == [0,1] && stolen.naps.map (·.by_) == [none,none]

/-! ## Teams and items -/

private def porters (need : Nat) (ahead : Array Nat := #[]) (time : Float := 40) : Round :=
  let a : Rumble := {name := "porters", level := floor_, starts := #[⟨-7,0,0⟩,⟨7,0,0⟩], scatter := 0, time
                     goal := .haul [⟨0,0,0⟩,⟨0,2,0⟩,⟨0,4,0⟩] #[⟨⟨-8,0,1⟩,⟨2,4,4⟩⟩,⟨⟨8,0,1⟩,⟨2,4,4⟩⟩] 20 need 5 ahead}
  a.round a.stage #[{fighter := body [], pilot := {exact_ with finish := 0}, team := some 0},{doll with team := some 1}]
#guard let r := porters 3; r.won == some 0 && r.nests == [3,0] && !r.stalled
-- There are only three items. The team with the most items wins at the end of the time.
#guard let r := porters 4; r.stalled && r.won == some 0 && r.nests == [3,0]
-- The head start counts for the need and for the end.
#guard (porters 4 #[1,0]).nests == [4,0] && (porters 3 #[0,3]).won == some 1 && (porters 9 #[0,3]).won == none
-- Everybody belongs to one team, so the round is over at once.
#guard let r := hug.round hug.stage #[{doll with team := some 4},{doll with team := some 4}]; r.won == some 4 && r.time < 0.1 && r.places == [0,0]

/-! ## Many rounds -/

private def yard : Rumble := {name := "yard", level := floor_ 7, starts := #[⟨-4,-4,0⟩,⟨4,4,0⟩,⟨-4,4,0⟩,⟨4,-4,0⟩], storm := some {ends := [{},⟨2,2,0⟩], wide := 12, narrow := 0, first := 5, last := 30}, time := 60}
private def crew (_ : Nat) (_ : Lab.Dice) : Array Seat := (Array.range 4).map fun _ => {fighter := body [{shove with daze := 30, push := 250}]}
private def shown (l : List (Array Seat × Round)) : String := reprStr (l.map (·.2))
-- The number of tasks does not change a result, and the seeds continue.
#guard shown (yard.play 9 crew (tasks := 1)) == shown (yard.play 9 crew (tasks := 4))
#guard shown ((yard.play 9 crew).drop 5) == shown (yard.play 4 crew (first := 5)) && shown (yard.play 4 crew) != shown (yard.play 4 crew (first := 5))
#guard (yard.play 0 crew).isEmpty && (yard.play 12 crew).all fun (_,r) => !r.stalled && r.out.length ≤ 4
private def cup : PointMatch := {places := [2,1], rounds := 3}
#guard (contests [yard] cup 3 crew).all fun (_,rows) => rows.length == 3 && rows.all (·.length == 4)
-- Another order of the places changes each row and not the rounds. The last seat of this order is always first.
#guard (contests [yard] cup 3 crew (rank := fun r => r.places.map (9 - ·))).map (·.2) == (contests [yard] cup 3 crew).map fun (_,rows) => rows.map (·.map (9 - ·))
-- A pilot who hides never hits or grabs, and it looks at the edge and stays on the floor until the time ends. The same pilot with `hides := 0` ends the duel.
private def shy : Pilot := {exact_ with care := 100, hides := 100, finish := 100, grab := 100}
#guard let r := duel 5 club (pilot := shy); r.hits.isEmpty && r.grabs == 0 && r.throws == 0 && r.stalled
#guard !(duel 5 club (pilot := {shy with hides := 0})).hits.isEmpty
-- The first part is the one of the plain matches. If all players get the first place in each round, a fight changes nothing.
#guard (hidden [yard] cup 6 crew).1 == mkRat ((contests [yard] cup 6 crew).countP fun (l,rows) => cup.champion? l.size rows == some 0) 6
#guard let (a,b) := hidden [yard] cup 6 crew (rank := fun r => r.places.map fun _ => 0); a == b
-- With the time alone a hiding player still wins 3 of 40 matches. If the number of opponents that a player threw out gives the places, it wins none and a fighter wins 7.
private def bold (r : Round) : List Nat :=
  let outs (i : Nat) : Nat := r.out.countP fun (who,_,e) => who != i && e == .beaten i
  (List.range 4).map fun i => (List.range 4).countP fun j => outs i < outs j
#guard hidden [yard] cup 40 crew == (4/40,3/40) && hidden [yard] cup 40 crew (rank := bold) == (7/40,0)

/-! ## Reports on a round that is written by hand -/

private def r : Round := {won := some 102, time := 50, side := #[100,101,102,103], out := [(1,10,.beaten 0),(0,30,.danger),(3,50,.slip)], naps := [⟨2,40,44,none⟩,⟨1,8,12,some 0⟩,⟨2,20,24,some 3⟩]}
#guard r.places == [2,3,0,1] && r.waits == [40,20,0] && r.table (· % 2) == [(0,2),(1,3),(0,0),(1,1)]
-- Seat 1 left while it slept. Seat 2 woke up twice. With a longer time after the sleep the last knockout does not count.
#guard r.revived == (2,3) && r.revived (keep := 10) == (1,2) && r.rose && r.chain (within := 20) == 2 && r.chain (within := 15) == 1
#guard causes [r,r] == {beaten := 2, danger := 2, slip := 2} && (causes [r]).all == 3 && lengths [r] == [50] && revival [] == 0
-- Without a winner the two fighters who are left share the first place.
#guard ({r with won := none, out := [(1,10,.slip),(0,30,.slip)]} : Round).places == [2,3,0,0]
-- The place of a team is the place of its last member.
#guard ({side := #[0,1,0,1], won := some 1, out := [(1,5,.slip),(0,9,.slip),(2,12,.slip)]} : Round).places == [2,0,2,0]

/-! ## Problems before a round -/

private def plain : List Brawler := [body [{shove with daze := 20}]]
#guard yard.issues plain == []
#guard {yard with starts := #[⟨-4,-4,0⟩,⟨-4,-3,0⟩,⟨40,0,0⟩]}.issues plain == [.badStart 2,.close 0 1]
#guard {yard with starts := #[{}]}.issues plain == [.invalid "starts"]
-- A storm that leaves a small circle does not end a round of peaceful fighters. Neither does one that closes too late.
#guard [none,some {frost with narrow := 1},some {frost with narrow := 0, last := 58}].all fun storm => {yard with storm}.issues plain == [.endless]
#guard {yard with storm := none, level := raft (some 9)}.issues plain == []
#guard {yard with sleep := {shield := 0}}.issues [body [{shove with daze := 60}]] == [.chain "x" "shove"]
#guard yard.issues [body [{shove with daze := 1, windup := 0.1}]] == [.sudden "shove"]
#guard yard.issues [body []] == [.invalid "x"] && {yard with gusts := [{gust with warn := 0}]}.issues plain == [.invalid "wind"]
#guard {yard with drops := [{weapon := {name := "bat", blow := {shove with daze := 1}}, at_ := ⟨99,0,0⟩}]}.issues plain == [.badPlace "bat"]
#guard {yard with goal := .haul [⟨99,0,0⟩] #[] 1 1, storm := none}.issues plain == [.badPlace "item"]

end GamelibTest.BlockoutRumble
