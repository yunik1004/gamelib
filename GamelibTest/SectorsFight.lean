import Gamelib.Space.Sectors.Fight

namespace GamelibTest.SectorsFight
open Gamelib Gamelib.Sectors Gamelib.Sectors.Fight
open Gamelib.Lab (Dice)

def body : Body := {height := 56, radius := 16, step := 24, eye := 41}
def room (name : String) (x y w h : Rat) (floor : Rat := 0) : Room String := {name, shape := Menu.Shape.box x y w h, floor, ceiling := 200}
/-- A hall, a door, a store and a low yard. -/
def map : Sectors String := {rooms := [room "hall" 0 0 512 512,{room "door" 512 224 32 64 with kind := .door, needs := ["key"]},room "store" 544 128 256 256,room "yard" 0 512 512 256 (-48)]}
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
def vest : Layer := {name := "vest", points := 1000, part := 1/2}
def bite : Foe := {imp with pain := 0, health := 100000, near := some {times := 30, sides := 1, reach := .touch 60, frames := #[(1,1)]}, far := none}
#guard let r := one (stage #[post bite ⟨100,64⟩ false]) 1 player {pack with layers := #[vest]}; r.ending == .dead && r.pack.shield "vest" == 1000 - 15*7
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
-- An effect without damage lasts for its ticks.
def whole : Effect := {name := "whole", takes := 0}
#guard (one (stage #[post bite ⟨100,64⟩ false]) 1 player (pack.gain whole (some 700)) 600).lost == 0
#guard 0 < (one (stage #[post bite ⟨100,64⟩ false]) 1 player (pack.gain whole (some 7)) 600).lost
-- Strong hands need fewer blows.
def fists (deals : Float) (marks : List String := []) : Report :=
  one {duel with posts := #[post {imp with far := none, pain := 0} ⟨200,200⟩ false]} 2 player ({pack with ammo := #[0], guns := #[true,false]}.gain {name := "strong", deals, marks})
#guard (fists 10).fired[0]! < (fists 1).fired[0]! && (fists 10 ["bow"]).fired[0]! = (fists 1).fired[0]!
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

/-! ## Effects and layers -/

def slow : Effect := {name := "slow", speed := 1/2}
#guard Active.add [⟨slow,some 3,none⟩] ⟨slow,some 9,none⟩ |>.map (·.left) |> (· == [some 9])
#guard (Active.next [⟨slow,some 1,none⟩,⟨whole,some 2,none⟩,⟨{slow with name := "ever"},none,none⟩]).map (fun a => (a.effect.name,a.left)) == [("whole",some 1),("ever",none)]
#guard Active.over [⟨slow,none,none⟩,⟨{slow with name := "mud"},none,none⟩] (·.speed) == 1/4 && Active.over [] (·.speed) == 1
-- The shield pays first, and the vest takes a half of the rest.
def shield : Layer := {name := "shield", points := 30, heals := some ⟨35,1,2⟩}
#guard let (l,n) := Layer.absorb #[shield,{vest with points := 20}] 50; (l.map (·.points),n) == (#[0,10],10)
#guard let (l,n) := Layer.absorb #[{vest with points := 5}] 50; (l.map (·.points),n) == (#[0],45)
-- The shield comes back after its wait and stops at its greatest value.
def worn : Array Layer := #[{shield with points := 27}]
#guard (Layer.grow worn 40 10)[0]!.points == 27 && (Layer.grow worn 45 10)[0]!.points == 29 && (Layer.grow (Layer.grow worn 45 10) 46 10)[0]!.points == 30
#guard Layer.whole #[shield,vest] == 30
-- A slow hero needs more time, and a stunned one stays where it is.
#guard (one (stage #[])).ticks + 10 < (one (stage #[]) 1 player (pack.gain slow)).ticks
#guard let r := one (stage #[]) 1 player (pack.gain {name := "stun", holds := true} (some 50)); (one (stage #[])).ticks + 50 ≤ r.ticks && r.ending == .won
#guard (one (stage #[]) 1 player (pack.gain {name := "stun", holds := true}) 200).ending == .late
-- A poison takes health past the layers, and an ointment gives it back up to the whole health.
def poison : Effect := {name := "poison", pulse := some (5,-2)}
/-- A giant that does nothing keeps the hero on the level. -/
def still : Stage := {stage #[post giant ⟨448,448⟩ true] with stops := ["never"], triggers := #[{fact := "never", at_ := ⟨0,0⟩, slain := ["giant"]}]}
#guard let r := one still 1 player ({pack with layers := #[shield]}.gain poison (some 50)) 100; r.pack.health == 80 && r.pack.shield "shield" == 30
#guard (one still 1 player ({pack with health := 90}.gain {name := "balm", pulse := some (5,3)} (some 50)) 100).pack.health == 100
#guard (one still 1 player (pack.gain poison) 1000).ending == .dead
-- Health comes back by itself.
#guard (one still 1 player {pack with health := 50, heals := some ⟨0,1,1⟩} 30).pack.health == 80
-- A shot gives an effect to its target: a frozen enemy does no harm, and a burning one dies without a second hit.
def chill (e : Effect) : Array Gun := #[hands,{gun with strike := {gun.strike with inflicts := some (e,70)}}]
#guard lost ((List.range 12).map fun k => play duel (chill {name := "ice", holds := true}) player pack (.ofSeed k)) < lost ((List.range 12).map fun k => one duel k)
def fired (l : List Report) : Nat := (l.map (·.fired[1]!)).sum
#guard fired ((List.range 12).map fun k => play duel (chill {name := "fire", pulse := some (3,-5)}) player pack (.ofSeed k)) < fired ((List.range 12).map fun k => one duel k)
-- An enemy can wear layers and give effects, too.
#guard fired (many duel) < fired (many {duel with posts := duel.posts.map fun p => {p with foe := {p.foe with layers := #[{shield with points := 60, heals := none}]}}})
def spit : Foe := {imp with near := none, far := some {(ball (.flight 10 0)) with times := 0, inflicts := some (poison,35)}}
#guard (List.range 12).any fun k => let r := one {duel with posts := duel.posts.map fun p => {p with foe := spit}} k; r.pack.health < 100
-- Shots at a hero in the mist miss more often.
def rifle : Foe := {imp with near := none, far := some {(ball (.line 0)) with frames := #[(5,1),(5,0)]}}
def riflemen : Stage := {duel with posts := duel.posts.map fun p => {p with foe := rifle}}
#guard lost (many riflemen player (pack.gain {name := "mist", blur := 0.78})) < lost (many riflemen)

/-! ## Magazines -/

def clip (reload : Nat) : Array Gun := #[hands,{gun with magazine := some 4, reload}]
#guard let p := pack.spend (clip 9)[1]! 1; p.ready (clip 9)[1]! 1 == 3 && p.rounds (clip 9)[1]! 1 == 203 && p.ammo == #[200] && (p.reload (clip 9)[1]! 1).ammo == #[199]
#guard let p : Pack := {pack with ammo := #[2], loaded := #[none,some 0]}; (p.reload (clip 9)[1]! 1).ready (clip 9)[1]! 1 == 2 && (p.reload (clip 9)[1]! 1).ammo == #[0]
#guard (pack.reload {gun with ammo := none, magazine := some 6} 1).ammo == #[200]
def clipped (reload : Nat) : List Report := (List.range 12).map fun k => play duel (clip reload) player pack (.ofSeed k)
#guard (clipped 40).all fun r => r.ending != .won || (0 < r.reloads && r.fired[1]! + (r.pack.rounds (clip 40)[1]! 1) == 204)
#guard ((clipped 10).map (·.ticks)).sum < ((clipped 100).map (·.ticks)).sum && (many duel).all (·.reloads == 0)
-- Without rounds the hero uses its hands.
#guard let r := play duel (clip 10) player {pack with ammo := #[0], loaded := #[none,some 1]} (.ofSeed 1); r.fired[1]! ≤ 1 && 0 < r.fired[0]!

/-! ## Powers -/

def with_ (x : Power) : Pack := {pack with powers := #[x]}
def uses (x : Power) (g : Stage := duel) (p : Player := player) : List Nat := (many g p (with_ x)).map (·.used[0]!)
def ward : Power := {name := "ward", acts := [.gain whole 70], moment := .near 400, cool := 140}
#guard lost (many duel player (with_ ward)) < lost (many duel) && (uses ward).all (0 < ·) && (uses ward duel {player with casts := false}).all (· == 0) && (uses ward (stage #[])).all (· == 0)
-- A short cooldown and more uses give more of them.
#guard (uses {ward with cool := 10000}).all (· == 1) && (uses {ward with cool := 10000, uses := 3}).sum > (uses {ward with cool := 10000}).sum && (uses {ward with cool := 30}).sum > (uses ward).sum
-- A grenade hits two enemies at once, and the report counts it after the guns.
def grenade : Power := {name := "grenade", acts := [.cast {times := 0, sides := 1, reach := .flight 16 140, frames := #[]}], moment := .near 600, cool := 100, busy := 15}
#guard (many duel player (with_ grenade)).any fun r => 0 < r.used[0]! && r.fired.size == 3 && r.fired[2]! == r.used[0]!
#guard fired (many duel player (with_ grenade)) < fired (many duel)
-- Medicine works only on a weak hero, and a patch gives points to one layer.
#guard let r := one still 1 player {with_ {name := "cure", acts := [.mend 40], moment := .weak, cool := 700} with health := 30} 100; r.pack.health == 70 && r.used == #[1]
#guard let r := one still 1 {player with dodge := 100} {with_ {name := "cell", acts := [.patch "shield" 50], moment := .weak, cool := 700} with layers := #[{shield with points := 0, heals := some ⟨9999,1,1⟩, most := 30}]} 100; r.pack.shield "shield" == 30
-- A dash leaves the way of a ball.
def leap : Power := {name := "leap", acts := [.dash 14 8], moment := .ball, cool := 60}
#guard (uses leap).any (0 < ·) && lost (many duel {player with dodge := 100} (with_ leap)) < lost (many duel {player with dodge := 100})

-- A dash alone starts only under fire. With a second act that helps, it also starts before.
def runs (x : Power) (g : Stage) : Nat := (one g 1 {player with dodge := 100} (with_ x) 200).used[0]!
def away : Power := {name := "away", acts := [.dash 14 8], moment := .near 900, cool := 9999}
def calm : Stage := {still with posts := still.posts.map fun p => {p with foe := {p.foe with near := none, far := none}}}
#guard runs away calm == 0 && runs {away with acts := [.dash 14 8,.gain whole 70]} calm == 1
-- A power that heals and gives an effect does not wait for a wound, but one that only heals does.
#guard runs {away with acts := [.mend 40]} calm == 0 && runs {away with acts := [.mend 40,.gain whole 70]} calm == 1
-- An effect that the hero has already is no reason for a second use.
#guard runs {away with acts := [.gain whole 9999], cool := 10} calm == 1
-- A blow at the eyes spoils the shots of the hero that has it. It does not protect this hero.
#guard let dim : Effect := {name := "dim", dizzy := 0.5}; Active.astray [{effect := dim}] [] == 0.5 && Active.astray [] [{effect := dim}] == 0
#guard let l := many duel player (pack.gain {name := "dim", dizzy := 0.5}); fired (many duel) < fired l && lost (many duel) < lost l
#guard lost (many riflemen) ≤ lost (many riflemen player (pack.gain {name := "dim", dizzy := 0.5}))

/-! ## Low walls -/

/-- A hall with a wall that is as high as a hero who bends down. -/
def yard : Sectors String := {rooms := [room "west" 0 0 400 512,room "wall" 400 100 32 312 44,room "gap" 400 412 32 100,room "north gap" 400 0 32 100,room "east" 432 0 480 512]}
def low : Stage := {duel with site := yard.site body id, start := ⟨370,256⟩, exit := ⟨850,256⟩, posts := #[post {rifle with health := 200} ⟨850,256⟩ false,post {rifle with health := 200} ⟨850,200⟩ false]}
def bent : Stage := {low with crouch := some ⟨30,24⟩}
#guard low.site.sees ⟨850,256⟩ 36 ⟨376,256⟩ 0 56 (fun _ => false) && !low.site.sees ⟨850,256⟩ 36 ⟨376,256⟩ 0 30 fun _ => false
def loader (g : Stage) (p : Player := player) (n : Nat := 24) : List Report := (List.range n).map fun k => play g #[hands,{gun with magazine := some 4, reload := 70}] p {pack with layers := #[{shield with heals := some ⟨70,1,1⟩}]} (.ofSeed k)
#guard (loader bent).any (0 < ·.crouched) && (loader low).all (·.crouched == 0) && (loader bent {player with covers := false}).all (·.crouched == 0)
#guard lost (loader bent) < lost (loader low)
-- An enemy that takes cover lives longer.
def shy (covers : Bool) : List Report := many {low with posts := low.posts.map fun p => {p with foe := {p.foe with covers}}}
#guard ((shy false).map (·.ticks)).sum < ((shy true).map (·.ticks)).sum
-- The hero waits for its shield before it goes on.
def tired (rests : Bool) : Report := one (stage #[]) 1 {player with rests} {pack with layers := #[{shield with points := 0, most := 30}]}
#guard (tired true).pack.shield "shield" == 30 && (tired false).ticks < (tired true).ticks

/-! ## Noise -/

def after (posts : Array Post) (n : Nat) (stops : List String := []) (guns : Array Gun := guns) : Internal.World :=
  let g := {stage posts with stops}
  let g := Internal.alone g guns player pack
  (List.range n).foldl (fun (x : Unit × Internal.World) _ => Internal.tick g x.2) ((),Internal.start g #[pack] (.ofSeed 5)) |>.2
def awake (w : Internal.World) (i : Nat) : Bool := w.units[i]!.mode != .sleep
/-- The first enemy gives the reason for a shot. The second one stands under the edge of the yard. It hears the shot and cannot see over the edge. -/
def listeners (deaf : Bool) : Array Post := #[post {imp with near := none, far := none, stride := 0.1} ⟨256,256⟩ true,post imp ⟨256,540⟩ deaf]
#guard !awake (after (listeners false) 5) 1
#guard awake (after (listeners false) 60) 1 && !awake (after (listeners true) 60) 1
-- A quiet gun wakes nobody.
#guard !awake (after (listeners false) 60 [] (guns.map ({· with quiet := true}))) 1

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
-- With `turns` the second hero comes first in each second tick. The box appears after one more tick, and then it goes to the other one.
def taker (r : Rules) (ticks : Nat) : List Nat :=
  let g : Game := {stage #[] with loot := #[(shellBox,⟨72,96⟩)],guns,players := Array.replicate 2 player,rules := r}
  let w := (Internal.land g (Internal.start g #[pack,pack] (.ofSeed 1))).2
  let w := (List.range ticks).foldl (fun w _ => (Internal.tick g {w with taken := w.taken.map fun _ => w.now+1 < ticks}).2) w
  w.heroes.toList.map (·.pack.ammo[0]!)
#guard taker two 1 == [201,200] && taker two 2 == [201,200] && taker {two with turns := true} 1 == [201,200] && taker {two with turns := true} 2 == [200,201]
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
