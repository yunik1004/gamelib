import Gamelib.Space.Sectors.Fight.Check

/-! Jumps, falls, pushes and the height of shots in `Sectors.Fight`. -/

namespace GamelibTest.SectorsAir
open Gamelib Gamelib.Sectors Gamelib.Sectors.Fight Gamelib.Sectors.Fight.Internal
open Gamelib.Lab (Dice)

def body : Body := {height := 56,radius := 16,step := 24,eye := 41}
def box (name : String) (x y w h : Rat) (floor : Rat := 0) (ceiling : Rat := 640) : Room String := {name,shape := Menu.Shape.box x y w h,floor,ceiling}
/-- One jump is 64 units high and takes 32 ticks. -/
def air : Air := {gravity := 0.5,jump := 8}
def hall : Site := ({rooms := [box "hall" 0 0 2048 512],decks := [{name := "deck",shape := Menu.Shape.box 1024 0 512 512,floor := 128}]} : Sectors String).site body id 60
def rifle : Gun := {name := "rifle",strike := {times := 10,sides := 1,reach := .line 0,frames := #[(5,1)]}}
def bomb : Gun := {name := "bomb",strike := {times := 1,sides := 1,reach := .flight 16 100,frames := #[(30,1)],push := (10,10)}}
def pack (l : List Nat) : Pack := {health := 100,ammo := #[],guns := (Array.range 2).map l.contains}
def stone : Pack := {pack [] with effects := [{effect := {name := "stone",holds := true}}]}
def player : Player := {react := 4,aim := 0,dodge := 100,turn := 0.5}
def rules (kits : Array Pack) : Rules := {fresh := pack [0],versus := true,kits,passes := true}
def game (kits : Array Pack) (a : Option Air := some air) (site : Site := hall) : Game := {site,start := ⟨64,256⟩,exit := ⟨64,64⟩,posts := #[],loot := #[],guns := #[rifle,bomb],players := Array.replicate kits.size player,rules := rules kits,air := a,push := (0.8,0.7)}
def world (g : Game) (l : List (Spot × Float)) : World :=
  let w := start g ((Array.range g.players.size).map g.rules.packOf) (.ofSeed 1)
  {w with heroes := w.heroes.mapIdx fun i m => let (p,z) := l.getD i (m.at_,m.z); {m with at_ := p,z}}
def run (g : Game) (n : Nat) (w : World) : World := n.fold (fun _ _ w => (tick g w).2) w
def change (w : World) (h : Nat) (f : Hero → Hero) : World := {w with heroes := w.heroes.modify h f}
def heights (g : Game) (n : Nat) (w : World) : List Float := ((List.range n).foldl (fun (l,w) _ => let w := run g 1 w; (w.heroes[0]!.z :: l,w)) ([],w)).1.reverse
def top (l : List Float) : Float := l.foldl max (-1e9)
def near (a b e : Float) : Bool := (a-b).abs ≤ e

/-! ## Jumps and falls -/

/-- One tick with a wish to jump and then others without one. -/
def hops (jumps : Nat) (n : Nat) (again : Nat := 0) (z : Float := 0) (p : Spot := ⟨300,256⟩) (air : Air := air) : List Float :=
  let g := game #[{pack [] with jumps},stone]
  let w := world g [(p,z),(⟨1900,40⟩,0)]
  let go (w : World) (hop : Bool) : World := ((soar g 0 ⟨0,0⟩ air).run (change w 0 ({· with hop}))).2
  ((List.range n).foldl (fun (l,w) k => let w := go w (k = 0 || (0 < again && k = again)); (w.heroes[0]!.z :: l,w)) ([],w)).1.reverse
#guard near (top (hops 1 60)) air.rise 5 && (hops 1 60).getLast? == some 0 && (hops 0 60).all (· == 0)
-- A second jump in the air needs a hero with two of them, and a hero cannot jump twice from the ground without it.
#guard 100 < top (hops 2 80 15) && near (top (hops 1 80 15)) (top (hops 1 80)) 0.01
-- Under a deck the head stops the jump. On the deck, the hero lands on the deck.
#guard near (top (hops 1 60 0 0 ⟨1200,256⟩ {air with jump := 11})) 64 0.01 && 100 < top (hops 1 60 0 0 ⟨300,256⟩ {air with jump := 11}) && (hops 1 60 0 128 ⟨1200,256⟩).getLast? == some 128 && near (top (hops 1 60 0 128 ⟨1200,256⟩)) (128+60) 5
/-- A fall from a height. -/
def falls (z : Float) (a : Air := air) : World := let g := game #[pack [],stone] (some a); run g 60 (world g [(⟨300,256⟩,z),(⟨1900,40⟩,0)])
#guard (falls 200).heroes[0]!.z == 0 && (falls 200).heroes[0]!.pack.health = 100
#guard let h := (falls 200 {air with hurts := some (100,0.5)}).heroes[0]!.pack.health; 45 ≤ h && h ≤ 52
#guard (falls 90 {air with hurts := some (100,0.5)}).heroes[0]!.pack.health = 100
-- A body stands on the first deck under it.
#guard let g := game #[pack [],stone]; (run g 30 (world g [(⟨1200,256⟩,300),(⟨1900,40⟩,0)])).heroes[0]!.z == 128
-- Without `air` a hero drops at once.
#guard let g := game #[stone,stone] none; (run g 1 (world g [(⟨300,256⟩,0)])).heroes[0]!.z == 0

/-! ## Computer players use the ways -/

/-- Two roofs with a gap, and a box before the first one. The exit is on the second roof. -/
def roofs (box_ : Rat) (climb : Rat) : Site := ({rooms := [box "street" 0 0 200 256,box "box" 200 0 64 256 box_,box "west" 264 0 200 256 80,box "gap" 464 0 64 256,box "east" 528 0 200 256 80]} : Sectors String).site body id climb
def climbs (box_ climb : Rat) (jumps : Nat) (a : Option Air) : End :=
  (Fight.play {site := roofs box_ climb,start := ⟨60,128⟩,exit := ⟨640,128⟩,posts := #[],loot := #[],air := a,push := (0.8,0.7)} #[rifle] player {pack [0] with jumps,guns := #[true]} (.ofSeed 1) 1500).ending
#guard climbs 40 60 1 (some air) == .won && climbs 40 0 1 none == .stuck && climbs 0 60 1 (some air) == .stuck
#guard climbs 0 120 2 (some air) == .won && climbs 0 120 1 (some air) == .stuck

/-! ## Shots have a height -/

def once (src dst : Spot × Float) (rise : Option Float) (strike : Option Strike := none) (length : Float := 2048) : Nat :=
  let g := game #[pack [0],stone]
  let w := world g [src,dst]
  100 - ((shoot g 0 (dst.1.sub src.1).unit 10 length (some 0) none strike rise).run w).2.heroes[1]!.pack.health
-- A flat shot passes under a hero in the air, and the right slope hits it.
#guard once (⟨100,256⟩,0) (⟨500,256⟩,100) (some 0) = 0 && once (⟨100,256⟩,0) (⟨500,256⟩,100) (some 0.23) = 10 && once (⟨100,256⟩,0) (⟨500,256⟩,0) (some 0) = 10 && once (⟨100,256⟩,0) (⟨500,256⟩,0) (some 0.2) = 0
-- The deck stops a shot from below.
#guard once (⟨1100,256⟩,0) (⟨1300,256⟩,128) (some 0.6) = 0 && once (⟨800,256⟩,0) (⟨1040,256⟩,128) (some 0.52) = 10
-- A fist does not reach up.
#guard once (⟨300,256⟩,0) (⟨330,256⟩,100) (some 2.6) (length := 64) = 0 && once (⟨300,256⟩,0) (⟨330,256⟩,20) (some 0.2) (length := 64) = 10
/-- The damage in a duel. The target floats at a height. -/
def duel (z : Float) (aim : Float) : Nat :=
  let float : Pack := {pack [] with effects := [{effect := {name := "float",soars := some (4,z)}}],health := 1000,most := 1000}
  let g := {game #[pack [0],float] with players := #[{player with aim},{player with dodge := 0,casts := false}]}
  (run g 200 (world g [(⟨300,256⟩,0),(⟨800,256⟩,z)])).heroes[0]!.dealt
#guard 200 < duel 200 0 && duel 200 0.08 < duel 200 0

/-! ## Blasts, pushes and things that fly -/

def burst (p : Spot) (z : Float) (at_ : Spot × Float) (push : Float × Float := (0,0)) (src : Nat := 1) (more : Nat := 0) : World :=
  let g := game #[{pack [] with health := 100+more,most := 100+more},stone]
  ((explode g).run {world g [at_,(⟨1900,40⟩,0)] with blasts := #[{at_ := p,z,damage := 100,source := lead g+src,push}]}).2
def lost (w : World) : Nat := 100-w.heroes[0]!.pack.health
#guard lost (burst ⟨300,256⟩ 0 (⟨300,256⟩,0)) = 100 && lost (burst ⟨300,256⟩ 0 (⟨300,256⟩,60)) = 40 && lost (burst ⟨300,256⟩ 0 (⟨300,256⟩,150)) = 0 && lost (burst ⟨1200,256⟩ 60 (⟨1200,256⟩,128)) = 0
-- A blast throws a body up and away, less at its edge, and it comes down again.
#guard let w := burst ⟨250,256⟩ 0 (⟨300,256⟩,0) (10,10); let m := w.heroes[0]!; 0 < m.v.x && 0 < m.vz && m.vz < 10 && m.vz < (burst ⟨290,256⟩ 0 (⟨300,256⟩,0) (10,10)).heroes[0]!.vz
#guard let g := game #[pack [],stone]; let w := burst ⟨290,256⟩ 0 (⟨300,256⟩,0) (10,10) 1 500; let l := heights g 80 w; 50 < top l && l.getLast? == some 0
-- The own blast lifts too. A body under a shield that takes nothing does not move.
#guard (burst ⟨290,256⟩ 0 (⟨300,256⟩,0) (10,10) 0).heroes[0]!.vz > 5
#guard let g := game #[(pack []).gain {name := "wall",takes := 0},stone]; ((shove g 0 ⟨1,0⟩ (9,9)).run (world g [])).2.heroes[0]!.vz == 0
-- Without `air` nothing pushes.
#guard let g := game #[pack [],stone] none; ((shove g 0 ⟨1,0⟩ (9,9)).run (world g [])).2.heroes[0]!.v.x == 0
-- A jetpack rises to its height and holds it, and the hero falls after its end.
#guard let g := game #[{pack [] with effects := [{effect := {name := "jet",soars := some (5,150)},left := some 100}]},stone]
  let l := heights g 200 (world g [(⟨300,256⟩,0),(⟨1900,40⟩,0)])
  near (l.getD 80 0) 152 6 && l.getLast? == some 0
-- A thrown ball flies over a rail that stops a straight one.
#guard let rail : Site := ({rooms := [box "hall" 0 0 1024 512],panels := [{a := ⟨400,0⟩,b := ⟨400,512⟩,low := 0,high := 60}]} : Sectors String).site body id
  let g := game #[pack [1],{stone with health := 1000,most := 1000}] (some air) rail
  let hit (arc : Float) := let w := world g [(⟨200,256⟩,0),(⟨600,256⟩,0)]
    1000 - (60 |>.fold (fun _ _ w => ((do flyBalls g; explode g).run w).2) ((launch g (lead g) ⟨1,0⟩ {bomb.strike with arc} 10 100 (lead g+1)).run w).2).heroes[1]!.pack.health
  hit 0 = 0 && 50 < hit 0.5

/-! ## Heights in the rules -/

-- An item and a zone on the deck do not count for a hero under it.
def coin (high : Option Float) : Drop := {name := "coin",use := fun p => some {p with held := "coin" :: p.held},high}
def takes (z : Float) (high : Option Float) : Bool := let g := {game #[pack [],stone] with loot := #[(coin high,⟨1200,256⟩)]}; ((handTick g).run (world g [(⟨1200,256⟩,z)])).2.heroes[0]!.pack.held.contains "coin"
#guard takes 0 none && !takes 128 none && takes 128 (some 128) && !takes 0 (some 128)
#guard let g := {game #[pack [],pack []] with rules := {rules #[pack [],pack []] with teams := #[1,2]}}
  let w := world g [(⟨1200,256⟩,0),(⟨1200,300⟩,128)]
  -- A hero under a low deck does not hold the zone on it.
  (crowds g w ⟨1200,256⟩ 100,crowds g w ⟨1200,256⟩ 100 (some 128),crowds g w ⟨1200,256⟩ 100 (some 90)) == (#[0,1,1],#[0,0,1],#[0,0,1])
-- Two bodies can stand over each other.
#guard let g := game #[pack [],stone]; let c (z : Float) := crowded g (world g [(⟨1200,300⟩,0),(⟨1200,256⟩,z)]) (lead g) ⟨1200,300⟩ ⟨1200,280⟩; c 0 && !c 128

/-! ## The way up -/

/-- A balcony over the middle of a hall. Only two crates at its far end lead up. -/
def loft : Site := ({rooms := [box "hall" 0 0 1024 512],decks := [
  {name := "balcony",shape := Menu.Shape.box 400 0 96 400,floor := 110},{name := "crate",shape := Menu.Shape.box 420 456 48 48,floor := 48},{name := "high crate",shape := Menu.Shape.box 420 400 48 56,floor := 96}]} : Sectors String).site body id 60
def fetch (site : Site) : World :=
  let g := {game #[pack [],stone] (some air) site with loot := #[({coin (some 110) with keep := 0},⟨448,200⟩)]}
  run g 600 (world g [(⟨200,200⟩,0),(⟨1000,40⟩,0)])
-- The item lies over the way of the hero. The hero does not stop below it but takes the long way over the crates.
#guard (fetch loft).heroes[0]!.pack.held.contains "coin" && !((fetch {loft with steps := loft.steps.map fun _ => 0,first := loft.first.map fun _ => 0}).heroes[0]!.pack.held.contains "coin")

/-! ## Mistakes in the rules -/

def leaper : Pack := {pack [0] with jumps := 2,powers := #[{name := "leap",acts := [.leap 9 0],moment := .near 300,cool := 9}]}
#guard (game #[pack [0],pack [1]]).issues == [] && (game #[pack [0],pack [0]] none).issues == [.grounded "bomb"]
#guard (game #[pack [0],leaper] none).issues == [.grounded "bomb",.grounded "pack of hero 1",.grounded "leap"]
#guard match (game #[pack [0],leaper]).issues with | [.climb a b] => near a 60 0.01 && near b 128 0.01 | _ => false
#guard {game #[pack [0],pack [0]] with loot := #[(coin (some 128),⟨1200,256⟩)]}.issues == [] && {game #[pack [0],pack [0]] with loot := #[(coin (some 128),⟨300,256⟩)]}.issues == [.wall "coin"]
end GamelibTest.SectorsAir
