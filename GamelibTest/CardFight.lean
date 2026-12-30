import Gamelib.Simulation.CardFight

/-! Rules of a card fight at their limits, the search of a turn, endless turns and broken tables. -/
namespace GamelibTest.CardFight
open Gamelib Gamelib.CardFight Lab

def cards : Array Card := #[
  {name := "Cut",cost := 1,effects := [.hit 6],up := some 1},{name := "Cut+",cost := 1,effects := [.hit 9],rank := 9},
  {name := "Wall",cost := 1,effects := [.block 5]},{name := "Look",cost := 0,effects := [.draw 1]},
  {name := "Oil",cost := 2,effects := [.theirs {open_ := 2}],once := true},{name := "Bite",cost := 1,effects := [.hit 3 2]},
  {name := "Storm",cost := 1,effects := [.hit 4 1 true]},{name := "Mud",cost := 0,effects := [],playable := false},
  {name := "Oath",cost := 0,effects := [.pay 3,.energy 2]},{name := "Bash",cost := 1,effects := [.hitBy .block 1]}]
def kinds : Array Kind := #[
  {name := "Rat",low := 10,high := 10,moves := #[{damage := 5,next := [1]},{damage := 2,hits := 3,mine := {power := 1},next := [0]}]},
  {name := "Slab",low := 60,high := 60,moves := #[{damage := 1}]},
  {name := "Thorn",low := 20,high := 20,aura := {spikes := 2},moves := #[{damage := 4,theirs := {open_ := 1,weak := 1},adds := [7]}]}]
def relics : Array Relic := #[{name := "Drum",every := 2,then_ := [.block 3]},{name := "Lamp",start := [.draw 1],turn := [.block 1]}]
def r : Rules := {cards,kinds,relics}
#guard r.issues == []

/-- A fight with a given hand. -/
def fightWith (hand : List Nat) (foes : List (Nat × Nat)) : CardFight :=
  {most := 30,health := 30,energy := 3,turn := 1,hand,foes := (foes.map fun (kind,health) => {kind,health,move := 0}).toArray}
def health (f : CardFight) : List Nat := f.foes.toList.map (·.health)
def one := fightWith [0,2,4,5,6,8,9] [(0,10)]

/-! Damage, block and marks -/
#guard health (one.play r 0 0) == [4] && (one.play r 0 0).energy == 2 && (one.play r 0 0).used == [0]
#guard health ((one.play r 5 0).play r 0 0) == [0] && ((one.play r 5 0).play r 0 0).cleared
-- Half again as much damage, and the card with `once` leaves the fight.
#guard health ((one.play r 4 0).play r 0 0) == [1] && (one.play r 4 0).used == []
#guard force r 7 {power := 1} {} == 8 && force r 7 {power := 1,weak := 1} {} == 6 && force r 7 {weak := 1} {open_ := 1} == 7
#guard shield r 5 {guard := 2} == 7 && shield r 5 {guard := 2,frail := 1} == 5
#guard ((one.play r 2 0).play r 9 0).foes.toList.map (·.health) == [5] && health (one.play r 9 0) == [10]
#guard health ((fightWith [6] [(0,10),(0,3)]).play r 6 0) == [6,0]
-- Spikes hurt for each hit, and block stops them.
def sharp : CardFight := {fightWith [5] [(2,20)] with foes := #[{kind := 2,health := 20,move := 0,aura := {spikes := 2}}]}
#guard (sharp.play r 5 0).health == 26 && (({sharp with block := 3} : CardFight).play r 5 0).health == 29
#guard (one.play r 8 0).health == 27 && (one.play r 8 0).energy == 5
/-! A play that is not possible changes nothing: no energy, no such card in the hand, a card that nobody can play, a fight that is over. -/
#guard ({one with energy := 0} : CardFight).play r 0 0 == {one with energy := 0} && one.play r 1 0 == one && one.play r 99 0 == one
#guard (fightWith [7] [(0,10)]).play r 7 0 == fightWith [7] [(0,10)] && (fightWith [0] [(0,0)]).play r 0 0 == fightWith [0] [(0,0)]
-- A relic acts after each second play.
#guard ({(({one with relics := [0]} : CardFight).play r 0 0) with foes := one.foes}.play r 5 0).block == 3 && (({one with relics := [0]} : CardFight).play r 0 0).block == 0

/-! Enemies -/
#guard one.danger r == 5 && (fightWith [] [(0,10),(0,0)]).danger r == 5
#guard ((one.answer r (.ofSeed 0)).1).health == 25 && (((one.play r 2 0).answer r (.ofSeed 0)).1).health == 30
#guard ((one.answer r (.ofSeed 0)).1).hand == [] && (((one.answer r (.ofSeed 0)).1).answer r (.ofSeed 0)).1.foes.toList.map (·.aura.power) == [1]
-- A mark from an enemy lasts for the next turn of the player and does not end at once.
#guard (((fightWith [] [(2,20)]).answer r (.ofSeed 0)).1).aura == {open_ := 1,weak := 1} && (((fightWith [] [(2,20)]).answer r (.ofSeed 0)).1).used == [7]
-- Rot takes its number and then loses one.
#guard let f := fightWith [] [(1,60)]
  let g := (({f with foes := f.foes.map ({· with aura := {rot := 4}})} : CardFight).answer r (.ofSeed 0)).1
  health g == [56] && g.foes.toList.map (·.aura.rot) == [3]
-- The enemies get stronger from turn `hurry` on, not before.
#guard let grow (turn : Nat) := (({fightWith [] [(1,60)] with turn} : CardFight).answer {r with hurry := 3,anger := 2} (.ofSeed 0)).1.foes.toList.map (·.aura.power)
  grow 2 == [0] && grow 3 == [2]

/-! Piles -/
#guard let f := (({one with hand := [],draw := [0],used := [2,2],due := 2} : CardFight).settle r (.ofSeed 1)).1; f.hand == [2,0] && f.used == [] && f.draw == [2]
#guard (({one with hand := [],due := 3} : CardFight).settle r (.ofSeed 1)).1.hand == []
#guard (({one with hand := List.replicate 9 0,draw := [2,2],due := 2} : CardFight).settle r (.ofSeed 1)).1.hand.length == 10
#guard let f := (CardFight.start r [0,0,0,2,2,2,2] [1] [0] 30 30 (.ofSeed 2)).1; let g := (f.begin_ r (.ofSeed 3)).1; g.hand.length == 6 && g.block == 1 && g.turn == 1

/-! Players -/
-- The search defeats the rat and does not block. Against damage that it cannot stop by force, it blocks.
#guard health ((turn_ r {} one (.ofSeed 0)).1) == [0]
#guard ((turn_ r {} (fightWith [2,2,2] [(1,60)]) (.ofSeed 0)).1).block ≥ 5
#guard plan r {} (fightWith [7] [(0,10)]) == [] && plan r {} (fightWith [] [(0,10)]) == []
def deck : List Nat := List.replicate 5 0 ++ List.replicate 4 2
#guard (List.range 20).all fun k => (fight r {} deck [] [0] 30 30 (.ofSeed k)).cleared
-- Random plays lose more health than the search.
#guard let lost (slip : Nat) := (plays 100 fun d => 30 - (fight r {slip} deck [] [0,2] 30 30 d).health).sum; lost 0 < lost 100
#guard fight r {} deck [] [0,2] 30 30 (.ofSeed 7) == fight r {} deck [] [0,2] 30 30 (.ofSeed 7)
-- A deck without damage never ends the fight, so nobody wins.
#guard let f := fight r {} [2,2,2,2,2] [] [1] 30 30 (.ofSeed 0); !f.over && f.turn == r.turns
#guard plays 19 (fun d => d) == (List.range 19).map Dice.ofSeed && plays 3 (fun d => d) 4 == [4,5,6].map Dice.ofSeed && plays 0 (fun d => d) == []

/-! Endless turns -/
#guard r.loops == [[(3,1)]] && ({r with cards := cards.set! 3 {name := "Look",cost := 1,effects := [.draw 2]}} : Rules).loops == [[(3,1),(8,1)]]
#guard (TurnPlay.bound? ⟨3,5⟩ (r.turnPlays [] [0,0,2,5])).map (·.2) == some 3 && (TurnPlay.bound? ⟨3,5⟩ (r.turnPlays [] [0,3])).isNone
-- A relic that draws after a play makes each card for no energy a suspect.
#guard let r' := {r with relics := #[{name := "Harp",every := 3,then_ := [.draw 1]}]}; r'.loops [0] == [[(3,1)],[(8,1)]]
-- A card that a player cannot play is not in the list.
#guard (r.turnPlays [] [7,0]).length == 1
#guard (fight {r with cards := cards.set! 3 {name := "Look",cost := 0,effects := [.hit 1,.draw 1]}} {} [3,3,3,3,3,3] [] [1] 30 30 (.ofSeed 0)).busiest == r.plays

/-! Broken tables -/
#guard ({r with cards := #[{name := "Cut",cost := 1,effects := [.add 5],up := some 9},{name := "Cut",cost := 0,effects := []}]} : Rules).issues ==
  ["card 'Cut' names an unknown card","card 'Cut' does nothing","enemy 'Thorn' adds an unknown card","the name 'Cut' is repeated"]
#guard ({r with kinds := #[{name := "A",low := 0,high := 3,moves := #[]},{name := "B",low := 5,high := 4,first := [2],moves := #[{next := [1]}]}]} : Rules).issues ==
  ["enemy 'A' has no move","enemy 'A' has a wrong health","enemy 'A' never attacks","enemy 'B' has a wrong health","enemy 'B' names an unknown move","enemy 'B' never attacks"]
/-! A random player. No card gets lost, except one with `once`, and the hand and the health keep their limits. -/
/-- The faults of one fight, and the number of cards that the player played. -/
def wander (seed : Nat) : List String × Nat := Id.run do
  let (f,d) := start r [0,0,0,2,2,3,4,5,6,8,9,9] [0,1] (if seed%2 = 0 then [0,2] else [1]) 60 60 (.ofSeed seed)
  let mut f := f
  let mut d := d
  let mut mind := Dice.ofSeed (seed+1000)
  let mut out := []
  let mut n := 0
  let size (f : CardFight) := f.hand.length+f.draw.length+f.used.length
  for _ in [0:12] do
    let (g,e) := f.begin_ r d
    if !g.over && size g ≠ size f then out := "start" :: out
    f := g
    d := e
    for _ in [0:20] do
      let l := (List.range cards.size).filter (f.canPlay r)
      let (k,e) := mind.roll (l.length+1)
      mind := e
      let some c := l[k]? | break
      let (g,e) := (f.play r c f.front).settle r d
      if !g.over && size g+(if (cards.getD c default).once then 1 else 0) ≠ size f then out := (cards.getD c default).name :: out
      if r.full < g.hand.length || g.most < g.health then out := "limit" :: out
      f := g
      d := e
      n := n+1
    if f.over then break
    let (g,e) := f.answer r d
    if !g.over && size g < size f then out := "end" :: out
    f := g
    d := e
    if f.over then break
  return (out,n)
#guard let l := (List.range 60).map wander; l.all (·.1.isEmpty) && 300 ≤ (l.map (·.2)).sum
end GamelibTest.CardFight
