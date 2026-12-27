import Gamelib.Space.Sectors.Fight

namespace GamelibTest.SectorsFight
open Gamelib Gamelib.Sectors Gamelib.Sectors.Fight
open Gamelib.Lab (Dice)

def body : Body := {height := 56, radius := 16, step := 24, eye := 41}
def room (name : String) (x y w h : Rat) (floor : Rat := 0) : Room String := {name, shape := Menu.Shape.box x y w h, floor, ceiling := 200}
/-- A hall, a door, a store and a low yard. -/
def map : Sectors String := ⟨[room "hall" 0 0 512 512,{room "door" 512 224 32 64 with kind := .door, needs := ["key"]},room "store" 544 128 256 256,room "yard" 0 512 512 256 (-48)]⟩
def site : Site := map.site body id

/-! ## The prepared level -/

#guard site.roomAt ⟨10,10⟩ == some 0 && site.roomAt ⟨528,256⟩ == some 1 && site.roomAt ⟨900,900⟩ == none && site.roomAt ⟨-1e30,0⟩ == none
#guard (site.feel ⟨15,100⟩ 16 fun _ => false).isNone && (site.feel ⟨16,100⟩ 16 fun _ => false).isSome
#guard (site.feel ⟨528,256⟩ 16 fun _ => true).isNone && (site.feel ⟨528,256⟩ 16 fun _ => false).isSome
-- The edge to the yard: the highest floor is the hall, and the lowest one is the yard.
#guard (site.feel ⟨100,510⟩ 16 fun _ => false).any fun (top,_,low) => top == 0 && low == -48
#guard site.sees ⟨100,256⟩ 41 ⟨700,256⟩ 0 56 (fun _ => false) && !site.sees ⟨100,256⟩ 41 ⟨700,256⟩ 0 56 fun _ => true
#guard !site.sees ⟨100,20⟩ 41 ⟨700,140⟩ 0 56 fun _ => false
#guard (site.hears 0 fun _ => false).toList == [true,true,true,true] && (site.hears 0 fun _ => true).toList == [true,false,false,true]
def cost (a b : Spot) (held : List String) : Nat := match site.stand a,site.stand b with | some a,some b => (site.spread a held).1[b]! | _,_ => 0
#guard cost ⟨64,64⟩ ⟨64,128⟩ [] == 8 && cost ⟨64,64⟩ ⟨128,128⟩ [] == 12
#guard cost ⟨64,64⟩ ⟨700,256⟩ [] == 1000000000 && cost ⟨64,64⟩ ⟨700,256⟩ ["key"] < 200
-- A fall leads into the yard, and no way leads back.
#guard cost ⟨64,64⟩ ⟨64,640⟩ [] < 100 && cost ⟨64,640⟩ ⟨64,64⟩ [] == 1000000000
-- The views agree with the exact ones on a grid of places.
#guard (List.range 8).all fun i => (List.range 8).all fun j =>
  let (a,b) : Menu.P × Menu.P := (⟨20+60*i,30⟩,⟨30+90*j,250⟩)
  (map.sees body a b 56) == site.sees (spot a) (((site.roomAt (spot a)).map (site.rooms[·]!.floor)).getD 0 + 41) (spot b) (((site.roomAt (spot b)).map (site.rooms[·]!.floor)).getD 0)
    (((site.roomAt (spot b)).map (site.rooms[·]!.floor)).getD 0 + 56) (fun _ => false)

/-! ## Fights -/

def gun : Gun := {name := "gun", ammo := some 0, strike := {times := 5, sides := 3, reach := .line 0.1, frames := #[(5,1),(10,0)]}}
def hands : Gun := {name := "hands", strike := {times := 2, sides := 10, reach := .touch 64, frames := #[(5,1),(12,0)]}}
def guns : Array Gun := #[hands,gun]
def pack : Pack := {health := 100, ammo := #[200], guns := #[true,true]}
def player : Player := {react := 12, aim := 0.05, dodge := 80, turn := 0.3}
def ball (reach : Reach) : Strike := {times := 3, sides := 8, reach, frames := #[(16,0),(6,1)]}
def imp : Foe := {name := "imp", kin := "imp", health := 60, stride := 8, beat := 3, radius := 20, height := 56, pain := 200, flinch := 4, far := some (ball (.flight 10 0)), near := some (ball (.touch 60)), urge := fun _ => 100}
def post (foe : Foe) (at_ : Spot) (deaf : Bool) : Post := {foe, at_, deaf}
def stage (posts : Array Post) : Stage := {site, start := ⟨64,64⟩, exit := ⟨448,64⟩, posts, loot := #[]}
def one (g : Stage) (seed : Nat := 1) (p : Player := player) (q : Pack := pack) (limit : Nat := 7000) : Report := play g guns p q (.ofSeed seed) limit
def many (g : Stage) (p : Player := player) (q : Pack := pack) : List Report := (List.range 24).map fun k => one g k p q

-- Nobody stands on the way. The run of 384 units takes about 25 ticks at full speed.
#guard let r := one (stage #[]); r.ending == .won && 20 ≤ r.ticks && r.ticks ≤ 60 && r.lost == 0
#guard (one (stage #[]) 1 player pack 10).ending == .late
-- The same seed gives the same fight.
#guard reprStr (one (stage #[post imp ⟨256,300⟩ false]) 3) == reprStr (one (stage #[post imp ⟨256,300⟩ false]) 3)
-- Good eyes and feet save health. The exit opens after the death of both enemies, so nobody can run past them.
def duel : Stage := {stage #[post imp ⟨256,300⟩ false,post imp ⟨300,300⟩ false] with triggers := #[{fact := "dead", at_ := ⟨0,0⟩, slain := ["imp"]}], stops := ["dead"]}
def lost (l : List Report) : Nat := (l.map fun r => r.lost).sum
#guard lost (many duel) < lost (many duel {player with dodge := 0}) && lost (many duel) < lost (many duel {player with react := 60})
#guard (many (stage #[post imp ⟨256,300⟩ false])).all fun r => r.killed ≤ 1 && r.pack.ammo[0]! ≤ 200
-- A locked door without a key, and the same way with the key behind the hero.
#guard (one {stage #[] with exit := ⟨700,256⟩}).ending == .stuck
def key : Drop := {name := "key", use := fun p => some {p with held := "key" :: p.held}}
#guard (one {stage #[] with exit := ⟨700,256⟩, loot := #[(key,⟨64,256⟩)], stops := ["key"]}).ending == .won
#guard (one {stage #[] with exit := ⟨700,256⟩, triggers := #[{fact := "key", at_ := ⟨400,400⟩}], stops := ["key"]}).ending == .won
-- The exit opens after the death of the enemy.
#guard let r := one {stage #[post {imp with far := none, near := none} ⟨256,300⟩ false] with triggers := #[{fact := "dead", at_ := ⟨0,0⟩, slain := ["imp"]}], stops := ["dead"]}; r.ending == .won && r.killed == 1
-- An item stays if nobody needs it, and it heals a wounded hero.
def cure : Drop := {name := "cure", use := fun p => if p.health < 100 then some {p with health := min 100 (p.health+25)} else none, heals := true}
#guard (one {stage #[] with loot := #[(cure,⟨200,64⟩)]} 1 player {pack with health := 50}).pack.health == 75
#guard (one {stage #[] with loot := #[(cure,⟨200,64⟩)]}).pack.health == 100
-- Armor takes its part, and the points of the armor pay for it.
def bite : Foe := {imp with pain := 0, health := 100000, near := some {times := 30, sides := 1, reach := .touch 60, frames := #[(1,1)]}, far := none}
#guard let r := one (stage #[post bite ⟨100,64⟩ false]) 1 player {pack with armor := 1000, save := 1/2}; r.ending == .dead && r.pack.armor == 1000 - 15*7
#guard (one {stage #[post bite ⟨100,64⟩ false] with hurt := 0} 1 player pack 700).pack.health == 100
-- A thing with a blast hurts the hero who stands beside it, and an enemy that starts it.
def keg : Foe := {name := "keg", kin := "keg", health := 1, stride := 0, beat := 1, radius := 10, height := 42, pain := 0, flinch := 0, burst := 90}
def shooter : Foe := {imp with name := "shooter", far := some {times := 1, sides := 1, reach := .line 0, frames := #[(5,1),(5,0)]}, near := none, urge := fun _ => 256, pain := 0, health := 100000}
#guard (many (stage #[post shooter ⟨400,300⟩ false,post keg ⟨100,100⟩ true])).any fun r => r.hurts.any fun (n,d) => n == "shooter" && 40 ≤ d
-- The floor hurts at each beat of the clock.
#guard (one {stage #[post {bite with near := none} ⟨300,300⟩ true] with site := {site with rooms := site.rooms.map ({· with hurts := 5})}} 1 {player with aim := 0} {pack with ammo := #[0]} 7000).hurts.any fun (n,d) => n == "" && 0 < d && d%5 == 0

-- The hero prefers a barrel beside an enemy, and the report counts the blast.
def pair : Stage := {stage #[post {imp with far := none, near := none, stride := 1, beat := 30} ⟨400,400⟩ false,post {keg with burst := 128} ⟨420,420⟩ true] with
  triggers := #[{fact := "dead", at_ := ⟨0,0⟩, slain := ["imp"]}], stops := ["dead"]}
#guard (many pair).any fun r => 0 < r.caught
#guard (many pair {player with tricks := false}).all (·.ending == .won)
-- The report counts shots, hits, the time of the fight and the damage of each room.
#guard (many duel).all fun r => (r.hits.zip r.fired).all (fun (a,b) => a ≤ b) && 0 < r.fired[1]! && 0 < r.fought && r.fought ≤ r.ticks
#guard (many duel).all fun r => (r.wounds.map (·.2)).sum == r.lost
-- The hero does not walk into a living body: a sleeping giant shuts the way through the door.
def giant : Foe := {imp with name := "giant", radius := 30, health := 1000000, stride := 0.1, near := none, far := none, pain := 0}
#guard (one {stage #[post giant ⟨528,256⟩ true] with exit := ⟨700,256⟩, stops := ["key"], loot := #[(key,⟨64,256⟩)]} 1 player pack 1500).ending == .late
#guard (one {stage #[] with exit := ⟨700,256⟩, stops := ["key"], loot := #[(key,⟨64,256⟩)]} 1 player pack 1500).ending == .won
-- A body near an edge finds its way from its own floor. The middle of the hero stands over the yard, and its side stands on the hall.
#guard ((site.stand ⟨300,522⟩ (some 0)).map (site.cells[·]!.floor)) == some 0 && ((site.stand ⟨300,522⟩ (some (-48))).map (site.cells[·]!.floor)) == some (-48)
-- A power without damage lasts for its ticks.
#guard (one (stage #[post bite ⟨100,64⟩ false]) 1 player {pack with powers := {whole := 700}} 600).lost == 0
#guard 0 < (one (stage #[post bite ⟨100,64⟩ false]) 1 player {pack with powers := {whole := 7}} 600).lost
-- Strong hands need fewer blows.
def fists (strong : Nat) : Report := one {duel with posts := #[post {imp with far := none, pain := 0} ⟨200,200⟩ false]} 2 player {pack with ammo := #[0], guns := #[true,false], strong}
#guard (one {duel with posts := #[post {imp with far := none, pain := 0} ⟨200,200⟩ false]} 2 player {pack with ammo := #[0], guns := #[true,false], strong := 10}).fired[0]! ≤ (fists 1).fired[0]!
-- A priest raises the dead, and another enemy sends out its reserves. Reserves do not count as killed.
def fought : Stage := {stage #[post {imp with near := none, far := none, health := 20} ⟨256,300⟩ false,post {imp with name := "priest", kin := "priest", health := 4000, near := none, far := none, raises := true, rises := false, pain := 0} ⟨300,360⟩ false] with
  triggers := #[{fact := "dead", at_ := ⟨0,0⟩, slain := ["priest"]}], stops := ["dead"]}
def risen (raises : Bool) : List Report := (List.range 8).map fun k => one {fought with posts := fought.posts.map fun p => {p with foe := {p.foe with raises := p.foe.raises && raises}}} k player {pack with ammo := #[4000]}
#guard (risen false).all fun r => r.killed == 2
#guard (List.range 8).any fun k => let a := (risen true)[k]!; let b := (risen false)[k]!; a.ticks != b.ticks || a.killed < 2
def mouth : Foe := {imp with name := "mouth", kin := "mouth", health := 400, near := none, far := some {times := 1, sides := 1, reach := .birth "skull", frames := #[(5,1),(20,0)]}, urge := fun _ => 256, pain := 0}
def skull : Foe := {imp with name := "skull", kin := "skull", health := 20, far := none}
def born (n : Nat) : List Report := many {stage (#[post mouth ⟨400,400⟩ false] ++ Array.replicate n {foe := skull, at_ := ⟨256,256⟩, deaf := true, reserve := true}) with triggers := #[{fact := "dead", at_ := ⟨0,0⟩, slain := ["mouth"]}], stops := ["dead"]}
#guard (born 3).any (·.hurts.any (·.1 == "skull")) && (born 0).all (·.hurts == []) && (born 3).all (·.killed ≤ 1)
-- In the nightmare the dead come back and stand on the way to the exit again.
#guard lost (many {duel with back := some 70, exit := ⟨300,640⟩}) ≥ lost (many {duel with exit := ⟨300,640⟩})
-- Rays of the great ball hit more than one enemy.
def bowl : Gun := {name := "bowl", ammo := some 0, strike := {times := 100, sides := 8, reach := .flight 25 0, frames := #[(20,0),(20,1)], rays := 40, rayDamage := 68}}
#guard (many duel player pack).length == 24 && ((List.range 8).any fun k => let r := play duel #[hands,bowl] player pack (.ofSeed k); r.ending == .won && r.fired[1]! == 1 && r.killed == 2)
-- A saved moment turns deaths into loads.
def hard : Stage := {duel with hurt := 4}
#guard let l := (List.range 16).map fun k => playSaved hard guns player pack (.ofSeed k) 100; l.all (·.ending == .won) && l.any (0 < ·.loads)
#guard ((List.range 16).map fun k => one hard k).any (·.ending == .dead)
#guard (playSaved {stage #[post bite ⟨100,64⟩ false] with exit := ⟨448,448⟩, hurt := 100} guns player pack (.ofSeed 1) 100 3).loads ≤ 3

/-! ## Noise -/

def after (posts : Array Post) (n : Nat) (stops : List String := []) : Internal.World :=
  let g := {stage posts with stops}
  let g := Internal.alone g guns player pack
  (List.range n).foldl (fun (x : Unit × Internal.World) _ => Internal.tick g x.2) ((),Internal.start g #[pack] (.ofSeed 5)) |>.2
def awake (w : Internal.World) (i : Nat) : Bool := w.units[i]!.mode != .sleep
/-- The first enemy gives the reason for a shot. The second one hears it behind the open edge of the yard and cannot see over it. -/
def listeners (deaf : Bool) : Array Post := #[post {imp with near := none, far := none, stride := 0.1} ⟨256,256⟩ true,post imp ⟨256,740⟩ deaf]
#guard !awake (after (listeners false) 5) 1
#guard awake (after (listeners false) 60) 1

/-! ## Several heroes -/

def two : Rules := {starts := #[⟨64,64⟩,⟨64,128⟩], fresh := pack}
def crew (g : Stage) (r : Rules := two) (n : Nat := 2) (seed : Nat := 1) (limit : Nat := 7000) (p : Player := player) : Match := playCrew g guns r (Array.replicate n p) (.ofSeed seed) limit
def crews (g : Stage) (r : Rules := two) (n : Nat := 2) (limit : Nat := 7000) (p : Player := player) : List Match := (List.range 12).map fun k => crew g r n k limit p
def held (m : Match) (fact : String) : List Bool := m.heroes.toList.map (·.report.pack.held.contains fact)
-- One hero with the same dice plays the same fight in both ways.
#guard (List.range 8).all fun k => reprStr (crew duel {two with starts := #[]} 1 k).heroes[0]!.report == reprStr (one duel k)
#guard (crew duel two 0).ending == .stuck
-- The first one at the exit ends the level for both.
#guard let m := crew (stage #[]); m.ending == .won && m.heroes.size == 2 && m.falls == []
-- One hero takes the key, and both can open the door. Nobody else learns of a thing that no door needs.
def locked : Stage := {stage #[] with exit := ⟨700,256⟩, stops := ["key"], loot := #[(key,⟨64,256⟩)]}
#guard let m := crew locked; m.ending == .won && held m "key" == [true,true]
#guard let m := crew {stage #[] with loot := #[({key with name := "map", use := fun p => some {p with held := "map" :: p.held}},⟨64,64⟩)]}; held m "map" == [true,false]
#guard (crew {locked with loot := #[]}).ending == .stuck
-- An item goes to one of them. An item that stays goes to both, and once to each in a life.
def shellBox : Drop := {name := "box", use := fun p => some {p with ammo := p.ammo.modify 0 (· + 1)}}
def boxes (r : Rules) : List Nat := (crew {stage #[] with loot := #[(shellBox,⟨72,96⟩)]} r 2 1 20).heroes.toList.map (·.report.pack.ammo[0]!)
#guard boxes two == [201,200] && boxes {two with stays := (· == "box")} == [201,201]
-- It comes back after its time, if the rules name it.
#guard (boxes {two with renew := some 5}).sum == 402 && boxes {two with renew := some 5, renews := fun _ => false} == [201,200]
-- An enemy who kills everybody ends the game. With a new life the heroes come back at their starts and keep the key.
def pit : Stage := {stage #[post {bite with stride := 12} ⟨200,64⟩ false] with exit := ⟨448,448⟩, hurt := 4, stops := ["never"], triggers := #[{fact := "never", at_ := ⟨0,0⟩, slain := ["imp"]}], loot := #[(key,⟨64,64⟩)]}
#guard let m := crew pit; m.ending == .dead && m.falls.length == 2 && m.falls.all fun f => f.by_.isNone && !f.own
#guard let m := crew pit {two with back := some 35} 2 1 3000; m.ending == .late && 4 < m.falls.length && m.falls.any (0 < ·.born) && m.falls.all (fun f => f.born = 0 || f.start < 2)
def keyed : Stage := {pit with site := {pit.site with rooms := pit.site.rooms.map ({· with hurts := 0})}, stops := ["key","never"]}
#guard let m := crew keyed {two with back := some 35} 2 1 3000; 2 < m.falls.length && held m "key" == [true,true]
-- A friend in the line of fire: the shots of a friend do the part of the damage that the rules give.
def beside (part : Float) : Nat := ((crews duel {two with friendly := part} 4).flatMap fun m => m.heroes.toList.flatMap fun h => (h.report.hurts.filter (·.1 == "another hero")).map (·.2)).sum
#guard beside 0 == 0 && beside 0.25 ≤ beside 4
-- Two heroes share the kills, and each kill counts once.
#guard (crews duel).all fun m => (m.heroes.toList.map (·.kills)).sum == 2 && m.heroes.toList.all fun h => h.frags == 0
-- The enemy turns to the hero whom it sees: the second one stands beside it, and the first one is behind the locked door.
#guard let m := crew {stage #[post bite ⟨650,200⟩ false] with stops := ["never"], triggers := #[{fact := "never", at_ := ⟨0,0⟩, slain := ["imp"]}]} {two with starts := #[⟨64,64⟩,⟨700,256⟩]} 2 1 200; m.heroes[0]!.report.lost == 0 && 0 < m.heroes[1]!.report.lost

/-! ## Heroes against each other -/

def arena : Rules := {two with starts := #[⟨64,64⟩,⟨448,448⟩,⟨64,448⟩,⟨448,64⟩], versus := true, back := some 35, frags := some 5}
#guard (crews (stage #[]) arena).all fun m => m.ending == .won && (m.heroes.toList.map (·.frags)).max? == some 5 && 5 ≤ m.falls.length
-- Each frag is the death of another one, and the exit does not end the game.
#guard (crews (stage #[]) arena 3).all fun m => (m.heroes.toList.map (·.frags)).sum == m.falls.countP (·.by_.isSome) - m.falls.countP (·.own)
#guard (crews (stage #[]) {arena with frags := none} 2 700).all (·.ending == .late)
-- The start after a death is far from the other one. Without chance it is the farthest place.
#guard (crews (stage #[]) arena).all fun m => (m.falls.filter (0 < ·.born)).all (·.start < 4)
def begun (far : Nat) : List Nat := ((crews (stage #[]) {arena with far, frags := some 20} 2 20000).flatMap fun m => (m.falls.filter (0 < ·.born)).map (·.start)).eraseDups
#guard (begun 3).length == 4
-- Without a new life the last one wins, and nobody wins if the last two die in one tick.
#guard let l := crews (stage #[]) {arena with back := none, frags := none} 3; l.any (·.ending == .won) && l.all fun m => m.falls.length == if m.ending == .won then 2 else 3
-- The better hero wins most matches.
#guard let l := (List.range 12).map fun k => playCrew (stage #[]) guns arena #[player,{player with react := 40, aim := 0.3, dodge := 10}] (.ofSeed k); 9 ≤ l.countP fun m => m.heroes[1]!.frags < m.heroes[0]!.frags
-- The own blast costs one frag.
def bomb : Gun := {name := "bomb", ammo := some 0, strike := {times := 1, sides := 1, reach := .flight 10 500, frames := #[(5,1),(10,0)]}}
def cramped : Match := playCrew {stage #[] with hurt := 3} #[hands,bomb] {arena with starts := #[⟨64,64⟩,⟨448,448⟩], fresh := {pack with guns := #[false,true]}, frags := none} #[{player with react := 0},{player with react := 0}] (.ofSeed 2) 4000
#guard cramped.heroes.toList.all fun h => h.frags ≤ (cramped.falls.countP (·.by_.isSome) : Nat)
#guard (cramped.heroes.toList.map (·.frags)).sum == (cramped.falls.countP (·.by_.isSome) : Int) - cramped.falls.countP (·.own) && cramped.falls.any (·.own)
end GamelibTest.SectorsFight
