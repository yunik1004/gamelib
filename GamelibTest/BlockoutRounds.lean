import Gamelib.Space.Blockout.Fight

namespace GamelibTest.BlockoutRounds
open Gamelib Blockout
open Solid (box)

def field (size : Float) := box "field" ⟨0,0,-0.5⟩ ⟨size,size,1⟩
def level (s : List Solid) (size : Float := 40) : Blockout := {solids := (field size :: s).toArray}
def east : Vec := ⟨1,0,0⟩
def walk (g : Blockout) (at_ : Vec) (n : Nat) (move : Vec) : Player :=
  ((g.beats n).foldl (fun (w,p) b => g.step b w p {move}) (g.begin_,({at_} : Player))).2

/-! ## Late starts, floors that disappear and contacts that hurt -/
def post (wait : Float) : Solid := {box "post" ⟨5,0,1⟩ ⟨1,1,2⟩ with drive := .path #[{},⟨4,0,0⟩] 4, wait}
#guard ((post 0).pose 1).at_.x == 7 && ((post 3).pose 1).at_.x == 5 && ((post 3).pose 4).at_.x == 7
def lid (gone : Option Float) : Blockout := {solids := #[{field 10 with gone}]}
#guard (walk (lid none) {} 80 {}).at_.z > -0.1 && (walk (lid (some 1)) {} 80 {}).at_.z < -3 && (walk (lid (some 1)) {} 38 {}).at_.z > -0.1
#guard (level [{post 0 with name := "x",drive := .free 5 5,wait := 1}]).issues == [.badDrive "x"]
-- Only a solid that reacts has a cap, and a pen holds the start.
def ball (cap : Option Float) (pen : Option Zone) : Solid := {name := "b",shape := .ball 0.5,at_ := ⟨0,0,6⟩,drive := .free 5 1000,cap,pen}
#guard (level [{post 0 with name := "x",cap := some 2}]).issues == [.badDrive "x"]
#guard (level [ball none (some ⟨⟨9,0,0⟩,⟨1,1,1⟩⟩)]).issues == [.badDrive "b"] && (level [ball (some 2) (some ⟨⟨0,0,4⟩,⟨4,4,6⟩⟩)]).issues == []
/-- The least height and the greatest speed of the ball in three seconds. -/
def drop_ (s : Solid) : Float × Float := Id.run do
  let g : Blockout := {solids := #[s],floor := -100}
  let mut w := g.begin_
  let mut out := (100,0)
  for b in g.beats 120 do
    w := (g.step b w {at_ := ⟨50,0,0⟩} {}).1
    if let some b := (w.bodies[0]?).join then out := (min out.1 b.frame.at_.z,max out.2 b.velocity.length)
  return out
#guard (drop_ (ball none none)).1 < -50 && (drop_ (ball none none)).2 > 40
#guard (drop_ (ball (some 2) none)).2 < 2.5
#guard 0.9 < (drop_ (ball none (some ⟨⟨0,0,4⟩,⟨4,4,6⟩⟩))).1
def bug (launch : Float) : Blockout := level [{name := "bug",shape := .ball 0.5,at_ := ⟨3,0,0.5⟩,hurts := true,launch}]
#guard (walk (bug 9) {} 40 east).hits == 1 && (walk (bug 9) ⟨3,0,2⟩ 24 {}).hits == 0 && (walk (bug 9) ⟨3,0,2⟩ 24 {}).velocity.z > 0
#guard (walk (bug 0) ⟨3,0,2⟩ 24 {}).hits == 1

-- A stomp removes the enemy, so the next player lands on the ground. Spikes stay.
def stomped (launch : Float) : World := ((bug launch).beats 24).foldl (init := (((bug launch).begin_,({at_ := ⟨3,0,2⟩} : Player)))) (fun (w,p) b => (bug launch).step b w p {}) |>.1
#guard (stomped 9).removed == [1] && (stomped 0).removed == []
#guard (((bug 9).beats 60).foldl (fun (w,p) b => (bug 9).step b w p {}) ({stomped 9 with steps := 0},({at_ := ⟨3,0,2⟩} : Player))).2.at_.z.abs < 0.1

/-! ## Rounds -/
def arena (g : Blockout) : Trail := {level := g, start := {}, finish := ⟨⟨15,0,1⟩,⟨4,30,3⟩⟩}
def row (n : Nat) (grip : Nat := 0) : List Bot := (List.range n).map fun i => {start := ⟨-3,i.toFloat*0.9-1,0⟩,grip,skill := 100}
-- A fall is final in a survival round. The round ends when enough players are out.
def shrink : Blockout := {solids := #[box "middle" ⟨0,0,-0.5⟩ ⟨3,3,1⟩,{box "side" ⟨-8,0,-0.5⟩ ⟨12.9,20,1⟩ with gone := some 0.5}]}
def far : List Bot := (List.range 4).map fun i => {start := ⟨-12,2*i.toFloat,0⟩}
#guard let r := (arena shrink).play (.survive {} 4) far 8; r.out.length == 4 && r.left == [] && r.finished == []
#guard ((arena shrink).play (.survive {} 2) far 8).out.length ≥ 2 && ((arena (level [])).play (.survive {} 2) far 3).out == []
-- Grabs slow both players. Nobody grabs with a grip of zero.
#guard let a := (arena (level [])).race (row 3) 8; let b := (arena (level [])).race (row 3 100) 8
  a.grabs == 0 && 0 < b.grabs && (a.finished.getLast?.map (·.2)).getD 0 < (b.finished.getLast?.map (·.2)).getD 99
def nest (x : Float) : Zone := ⟨⟨x,0,1⟩,⟨3,20,3⟩⟩
def haul (items time : Nat) (grip : Nat := 0) : Race :=
  (arena (level [])).play (.haul ⟨{},⟨2,20,3⟩⟩ #[nest (-8),nest 8] items #[0,1,0,1])
    ((List.range 4).map fun i => {start := ⟨if i%2 = 0 then -8 else 8,2*(i/2).toFloat,0⟩,grip}) time.toFloat
#guard [0,2,4,8].all fun t => let r := haul 6 t; r.nests.sum + r.pile == 6
#guard (haul 6 0).nests == [0,0] && (haul 40 10).nests.all (2 ≤ ·)
#guard (haul 40 8 100).grabs != 0 || (haul 2 12 100).grabs != 0
#guard ((arena (level [])).race (row 2) 2).places.length == 2
-- A ball that no player touched scores one point and returns to its start.
def kicked : Trail := arena (level [{name := "ball",shape := .ball 1,at_ := ⟨0,0,1⟩,drive := .free 8 1000 0 ⟨6,0,0⟩}])
#guard [4,6].all fun time => (kicked.play (.goals "ball" #[⟨⟨-18,0,1⟩,⟨3,10,4⟩⟩,⟨⟨12,0,1⟩,⟨3,10,4⟩⟩] #[0])
  [{start := ⟨-15,15,0⟩,delay := 100000,skill := 0}] time).nests == [1,0]

/-! ## Arrivals in one step -/
/-- Two bots run side by side to the finish. The bot in the left lane runs on a belt, with 9 instead of 6 meters per second. `swap` changes the numbers of the bots. -/
def lanes (left right : Float) (belt : Float := 3) (swap : Bool := false) (seed : Nat := 1) : List (Nat × Float) :=
  let track : Solid := {box "belt" ⟨5,3,0.05⟩ ⟨60,3,0.1⟩ with belt := ⟨belt,0,0⟩}
  let bot (start : Vec) : Bot := {start,lane := start.y,skill := 0,aim := 0,delay := 1}
  let bots := [bot ⟨left,3,if belt == 0 then 0 else 0.1⟩,bot ⟨right,-3,0⟩]
  ((arena (level (if belt == 0 then [] else [track]))).race (if swap then bots.reverse else bots) 4 seed).finished
def step_ (time : Float) : Nat := (time/0.025).floor.toUInt64.toNat
/-- The number of the first bot, if both arrive in one step. -/
def first? (l : List (Nat × Float)) : Option Nat := match l with | [a,b] => if step_ a.2 == step_ b.2 then some a.1 else none | _ => none
-- The fast bot starts 6.22 or 6.28 meters farther back. It enters the finish before or after the slow bot, in the same step. The number of the bot changes nothing.
#guard [false,true].map (fun swap => first? (lanes (-6.22) 0 (swap := swap))) == [some 0,some 1]
-- In the second case the fast bot ends the step deeper in the finish, although it enters later. The order of the turns gave the bots the same place for both numbers.
#guard [false,true].map (fun swap => first? (lanes (-6.28) 0 (swap := swap))) == [some 1,some 0]
#guard match lanes (-6.28) 0 with
  | [(_,slow),(_,fast)] => let rest (t : Float) := (step_ t).toFloat + 1 - t/0.025; rest slow * 6 < rest fast * 9
  | _ => false
-- In an exact tie the lot decides. Over 200 seeds each bot wins about half.
#guard let l := (List.range' 1 200).filterMap fun seed => first? (lanes 0 0 0 false seed); l.length == 200 && 85 ≤ l.count 0 && l.count 0 ≤ 115
#guard match lanes 0 0 0 with | [(_,a),(_,b)] => a == b | _ => false
#guard arrivals 1 [(4,2),(0,2),(7,1)] == arrivals 1 [(7,1),(0,2),(4,2)] && (arrivals 1 [(4,2),(0,2),(7,1)]).head? == some (7,1)
-- Four players stand on a floor that disappears, so they fall at the same time. Over 40 seeds each of them is the first one out.
def waiters : List Bot := ({start := {},skill := 0} : Bot) :: far.map ({· with delay := 100000})
#guard let l := (List.range' 1 40).filterMap fun seed => ((arena shrink).play (.survive {} 4) waiters 4 seed).out.head?; l.length == 40 && (List.range' 1 4).all fun i => 4 ≤ l.countP (·.1 == i)

/-! ## The number of a player gives no advantage -/
/-- How often each of four equal bots wins over 400 seeds. The start places move on by one bot with each seed. -/
def victories (delay grip : Nat) : List Nat :=
  let firsts := (List.range' 1 400).filterMap fun seed =>
    ((arena (level [])).race ((List.range 4).map fun i => {start := ⟨-3,3*((i+seed)%4).toFloat-4.5,0⟩,grip,skill := 0,aim := 5,delay}) 6 seed).finished.head?
  (List.range 4).map fun i => firsts.countP (·.1 == i)
-- A fair share is 100 wins with a standard deviation of 9. The bots win also if they grab each other. The rule before gave the first decision to the lowest number, which won each race.
#guard [0,40].all fun grip => (victories 14 grip).sum == 400 && (victories 14 grip).all fun n => 70 ≤ n && n ≤ 130
/-- In how many of 200 rounds the first of two bots is the one. -/
def half (first : Nat → Option Nat) : Bool := let l := (List.range' 1 200).filterMap first; l.length == 200 && 75 ≤ l.count 0 && l.count 0 ≤ 125
-- Two idle bots at one place push each other apart. Each of them goes to the west in about half of the rounds.
#guard half fun seed => match ((arena (level [])).race (List.replicate 2 {start := ⟨-3,0,0⟩,delay := 100000}) 0.1 seed).places with
  | [a,b] => if a.x < b.x then some 0 else if b.x < a.x then some 1 else none
  | _ => none
-- The third bot reaches both bots in front of it and grabs one of them. The other one arrives first.
#guard half fun seed => ((arena (level [])).race [{start := ⟨-3,0.45,0⟩,lane := 0.45,skill := 0,aim := 0,delay := 1},{start := ⟨-3,-0.45,0⟩,lane := -0.45,skill := 0,aim := 0,delay := 1},
  {start := ⟨-3.7,0,0⟩,skill := 0,aim := 0,delay := 1,grip := 100}] 6 seed).finished.head?.map (·.1)
/-- One bot of the third team and two goals at equal distances. The bot chooses each goal in about half of the rounds. -/
def choice (seed : Nat) : List Nat :=
  let ball : Solid := {name := "ball",shape := .ball 1,at_ := ⟨0,0,1⟩,drive := .free 8 1000}
  ((arena (level [ball])).play (.goals "ball" #[⟨⟨0,-5,1⟩,⟨12,3,4⟩⟩,⟨⟨0,5,1⟩,⟨12,3,4⟩⟩,⟨⟨-18,0,1⟩,⟨1,1,1⟩⟩] #[2]) [{start := ⟨-3,0,0⟩,skill := 0,aim := 0,delay := 4}] 5 seed).nests
#guard half fun seed => match choice seed with | [a,b,_] => if a < b then some 0 else if b < a then some 1 else none | _ => none

/-! ## Chases -/
def hero : Fighter := {health := 100,damage := 20,reach := 2.2,windup := 0.25,recover := 0.35,speed := 6}
def grunt (x y : Float) : Foe := {patrol := {stops := #[⟨x,y,0⟩,⟨x,y+6,0⟩],period := 8,range := 12,cone := 180},fighter := {health := 60,damage := 12}}
def wide (s : List Solid := []) : Trek := {level := level s 200}
def run : List Trek.Leg := [⟨{input := {move := east}},600⟩]
def flee (t : Trek) (f : List Foe) : Clash := t.clash hero f {} (.follow {start := {},marks := [⟨60,0,0⟩]} run)
#guard let c := flee (wide) [grunt 6 6]; c.won && c.chased.length == 1 && c.lost == 1 && c.kills == 0
#guard (flee wide [grunt 6 40]).chased == []
#guard (flee (wide [box "wall" ⟨30,3,2⟩ ⟨80,0.5,4⟩]) [grunt 6 6]).chased == []
-- A slow player does not escape. The windup gives a runner time to leave.
def slow : Trek := {wide with level := {(level [] 200) with runner := {speed := 2}}}
#guard let c := flee slow [grunt 6 2]; !c.won && c.health == 0

-- The enemy loses sight behind a long wall and follows the way around its end.
def bend : List Trek.Leg := [⟨{input := {move := ⟨0,1,0⟩}},100⟩,⟨{input := {move := east}},40⟩,⟨{input := {move := ⟨0,-1,0⟩}},90⟩,⟨{},400⟩]
def corner (lose : Float) : Clash := (wide [box "wall" ⟨3,0,3⟩ ⟨0.6,25,6⟩]).clash hero
  [{grunt (-9) 0 with lose}] {} (.follow {start := {},marks := [⟨90,0,0⟩]} bend) 14
#guard (corner 9).health < 100 && (corner 0.5).lost ≥ 1 && (corner 0.5).health > (corner 9).health

/-! ## Fights -/
def duel (foes : List Foe) (dodge : Nat) (seed : Nat := 1) : Clash := (wide).clash hero foes {} (.attack dodge) 60 seed
#guard (duel [grunt 6 0] 0).won && (duel [grunt 6 0] 0).kills == 1 && (duel [] 0).won
#guard (duel [grunt 6 0,grunt 8 2] 0).health ≤ (duel [grunt 6 0] 0).health
def giant : Foe := {grunt 8 0 with fighter := {health := 300,damage := 34,reach := 3,windup := 0.8,recover := 1}}
#guard !(duel [giant] 0).won && (duel [giant] 100).won && (duel [giant] 100).health == 100
#guard ((wide).dodgeNeeded hero [giant] {}).any (0 < ·) && (wide).dodgeNeeded hero [grunt 6 0] {} == some 0
#guard (wide).dodgeNeeded {hero with damage := 0} [giant] {} 3 10 == none
#guard reprStr (duel [giant] 50 3) == reprStr (duel [giant] 50 3)
-- Skills, their pauses and elements.
def mage : Fighter := {hero with skills := [{damage := 60,reach := 8,every := 6,element := "fire"}]}
def ice : Foe := {giant with fighter := {giant.fighter with weak := [("fire",3),("",0.5)]}}
def timed (h : Fighter) (f : Foe) := (wide).clash h [f] {} (.attack 100)
#guard (timed mage giant).time < (timed hero giant).time && (timed mage ice).time < (timed mage giant).time
#guard (timed hero ice).time > (timed hero giant).time && ice.fighter.takes "fire" 10 == 30 && ice.fighter.takes "ice" 10 == 10
def breath : Foe := {giant with fighter := {giant.fighter with skills := [{damage := 70,reach := 9,every := 5,first := 1}]}}
#guard (duel [breath] 0).time < (duel [giant] 0).time

-- A skill is no part of a row of basic attacks, so the first basic attack after it has the first factor.
def brawler (skills : List Skill) : Foe := {grunt 2 0 with fighter :=
  {health := 100,damage := 10,reach := 5,windup := 0.5,recover := 2,combo := [1,3],skills}}
def endure (f : Foe) (time : Float) : Float :=
  ((wide).clash {hero with health := 1000,damage := 0} [f] {} (.follow {start := {},marks := [⟨90,0,0⟩]} []) time).health
def losses (f : Foe) : List Float := ((List.range 24).map fun k => endure f (k.toFloat/4+0.1)).eraseDups
#guard losses (brawler []) == [1000,990,960,950,920] && losses (brawler [{damage := 5,reach := 5,every := 100}]) == [1000,995,985,955]

/-! ## Ways around walls -/
def maze : Blockout := level [box "wall" ⟨5,2,1.5⟩ ⟨0.4,16,3⟩,box "step" ⟨-5,0,0.4⟩ ⟨3,3,0.8⟩,box "block" ⟨-5,8,1.5⟩ ⟨3,3,3⟩]
def map := nav maze {} 14
#guard map.floor.contains (4,0) && !map.floor.contains (5,0) && map.floor.contains (6,0) && !map.floor.contains (15,0)
-- The wall ends eight meters south of the start. A low step is a place and a high block is not.
#guard (map.field (6,0))[((4,0) : Int × Int)]? == some 16 && ((map.floor[((-5,0) : Int × Int)]?).getD 0) > 0.75 && !map.floor.contains (-5,8)
#guard (map.field (5,0)).isEmpty && (nav maze ⟨5,0,0⟩ 5).floor.isEmpty
-- The player walks around the long end. The enemy knows the short end and arrives earlier.
def ends : List Trek.Leg := [⟨{input := {move := ⟨0,1,0⟩}},75⟩,⟨{input := {move := east}},60⟩,⟨{input := {move := ⟨0,-1,0⟩}},90⟩,⟨{},400⟩]
def short := {wide with level := {maze with solids := maze.solids.set! 0 (field 200)}}.clash hero
  [{grunt 0 (-3) with lose := 20}] ⟨2,0,0⟩ (.follow {start := ⟨2,0,0⟩,marks := [⟨90,0,0⟩]} ends) 12
#guard short.health < 100

/-! ## Attacks in a row, medicine and partners -/
def fast : Fighter := {hero with combo := [1,1,2]}
#guard (timed fast giant).time < (timed hero giant).time
def medic : Fighter := {hero with heal := some {amount := 60,uses := 3,under := 50}}
def brute : Foe := {grunt 6 0 with fighter := {health := 300,damage := 20}}
def meet (h : Fighter) (allies : List Ally := []) := (wide).clash h [brute] {} (.attack 0) 60 1 allies
#guard !(meet hero).won && (meet medic).won
#guard (meet hero [{fighter := hero,start := ⟨0,3,0⟩},{fighter := hero,start := ⟨0,-3,0⟩}]).won

/-! ## Hiding places -/
def closet : Zone := ⟨⟨0,10,1⟩,⟨3,3,3⟩⟩
def hide (steps : Nat) := (wide [box "screen" ⟨4,8,1.5⟩ ⟨0.4,16,3⟩]).clash hero [{grunt 9 9 with leash := 12}] ⟨0,0,0⟩
  (.follow {start := {},marks := [⟨0,90,0⟩]} [⟨{input := {move := ⟨0,1,0⟩}},steps⟩,⟨{},300⟩]) 10 1 [] [closet]
#guard (hide 68).health == 100
-- The enemy hears nobody and sees no screen here, so only the hiding place protects the player.
def walker : Foe := {grunt 0 0 with patrol := {stops := #[⟨14,10,0⟩,⟨5,10,0⟩],period := 12,range := 6}}
def bare (hides : List Zone) := (wide).clash hero [walker] ⟨0,10,0⟩ (.follow {start := ⟨0,10,0⟩,marks := [⟨0,90,0⟩]} [⟨{},600⟩]) 14 1 [] hides
#guard (bare [closet]).health == 100 && (bare [closet]).chased == [] && (bare []).health < 100 && (bare []).chased != []

/-! ## Walls, doors and reactions in a fight -/
def screen := box "screen" ⟨3,0,1.5⟩ ⟨0.4,8,3⟩
def archer : Fighter := {hero with reach := 12}
def still : Foe := {giant with patrol := {giant.patrol with stops := #[⟨6,0,0⟩],range := 0}}
-- The archer cannot shoot through the wall and walks around it.
#guard (timed archer still).won && ((wide [screen]).clash archer [still] {} (.attack 0)).won
#guard ((wide [screen]).clash archer [still] {} (.attack 0)).time > (timed archer still).time + 1
#guard (({wide [box "hall" ⟨3,0,3⟩ ⟨0.4,400,6⟩] with smooth := ["hall"]} : Trek).clash archer [still] {} (.attack 0) 20).kills == 0
-- The key opens the only door, and the player walks through it.
def gate (keyed : Bool) := (wide ([box "left" ⟨3,-16,3⟩ ⟨0.4,30,6⟩,box "right" ⟨3,16,3⟩ ⟨0.4,30,6⟩,
  {box "door" ⟨3,0,1.5⟩ ⟨0.4,2,3⟩ with needs := ["key"]},
  {name := "key",shape := .ball 0.3,at_ := ⟨0,5,0.5⟩,kind := .item}])).clash hero [] {}
  (.visit ((if keyed then [(⟨0,5,0⟩,0)] else []) ++ [(⟨8,0,0⟩,0)])) 20
#guard (gate true).won && !(gate false).won && (gate false).at_.x < 3
def melt : List Reaction := [⟨"ice","fire",2,8,0⟩]
#guard (react melt ("ice",1) "fire" 3).1 == 2 && (react melt ("ice",1) "fire" 3).2.1.1 == ""
#guard (react melt ("ice",1) "fire" 10).1 == 1 && (react melt ("fire",1) "ice" 2) == (1,("ice",2),0) && (react melt ("ice",1) "" 2).2.1.1 == "ice"
def frost : Fighter := {hero with element := "ice",skills := [{damage := 60,reach := 8,every := 6,element := "fire",first := 2}]}
def melted (r : List Reaction) := (wide).clash frost [giant] {} (.attack 100) 60 1 [] [] r
#guard (melted melt).won && (melted melt).time < (melted []).time

/-! ## Missiles and stops -/
def bow (speed : Float) : Foe := {grunt 14 0 with patrol := {stops := #[⟨13,0,0⟩,⟨12,0,0⟩],period := 60,range := 40},fighter := {health := 200,damage := 10,reach := 14,windup := 0.6,recover := 0.8,shot := speed},leash := 60}
def strafe : List Trek.Leg := [⟨{input := {move := ⟨0,1,0⟩}},400⟩]
def run_ (speed : Float) := (wide).clash hero [bow speed] {} (.follow {start := {},marks := [⟨90,0,0⟩]} strafe) 2
def idle (speed : Float) := (wide).clash hero [bow speed] {} (.follow {start := {},marks := [⟨90,0,0⟩]} [⟨{},400⟩]) 6
-- A slow arrow misses a player who runs past. An attack without a missile hits.
#guard (idle 12).health < 100 && (run_ 12).health == 100 && (run_ 0).health < 100
def lined (dodge : Nat) := (wide).clash hero [bow 12] {} (.attack dodge) 40
#guard (lined 100).won && (lined 100).health > (lined 0).health
def shooter : Fighter := {hero with reach := 14,shot := 20}
#guard (timed shooter giant).won && (timed shooter still).time > (timed archer still).time
def ice_ : Fighter := {hero with element := "water",skills := [{damage := 1,reach := 8,every := 6,element := "ice",first := 1}]}
def freeze : List Reaction := [⟨"water","ice",1,8,3⟩]
def chilled (r : List Reaction) := (wide).clash ice_ [giant] {} (.attack 0) 60 1 [] [] r
#guard (react freeze ("water",0) "ice" 1).2.2 == 3 && (chilled freeze).time > (chilled []).time

-- An arc needs a higher aim and still hits. A fighter who leads hits a runner.
def lob : Foe := {bow 12 with fighter := {(bow 12).fighter with drop := 9}}
def aimed : Foe := {lob with fighter := {lob.fighter with lead := true}}
def shot_ (f : Foe) (way : List Trek.Leg) (time : Float) := (wide).clash hero [f] {} (.follow {start := {},marks := [⟨90,0,0⟩]} way) time
#guard (shot_ lob [⟨{},400⟩] 6).health == (idle 12).health && (shot_ lob strafe 2).health == 100 && (shot_ aimed strafe 2.5).health < 100
#guard lob.fighter.launch 10 ⟨20,0,0⟩ {} == ⟨10,0,9⟩ && aimed.fighter.launch 10 ⟨20,0,0⟩ ⟨0,3,1⟩ == ⟨10,3,9⟩

/-! ## Rising floors and ball rounds -/
def tower (rise : Float) : Trail where
  level := {solids := ((List.range 12).map fun k => box s!"stair {k}" ⟨3*k.toFloat,0,0.8*k.toFloat-0.5⟩ ⟨3,8,1⟩).toArray,floor := -3,rise,calm := 2}
  start := {}
  marks := [⟨15,0,4⟩]
  finish := ⟨⟨33,0,9⟩,⟨3,8,3⟩⟩
#guard (tower 0.5).level.floorAt 80 == -3 && ((tower 0.5).level.floorAt 160 + 2).abs < 0.01
#guard (tower 0.5).run?.script?.any ((tower 0.5).confirms ·) && (tower 3).run?.script?.isNone
#guard ((tower 0.5).race [{start := {}}] 30).finished.length == 1 && ((tower 3).race [{start := {}}] 30).out.length == 1
/-- A feather hangs over the last mark before a pit of 12 m. Nobody crosses the pit without it. -/
def pit (back : List String) : Trail where
  level := {solids := #[box "near" ⟨0,0,-0.5⟩ ⟨12,8,1⟩,box "brink" ⟨9,0,-0.5⟩ ⟨6,8,1⟩,box "far" ⟨30,0,-0.5⟩ ⟨12,8,1⟩,
    {name := "feather",shape := .ball 0.3,at_ := ⟨10,0,0.8⟩,kind := .item 0 1}]}
  start := {}
  marks := [⟨10,0,0⟩]
  finish := ⟨⟨30,0,1⟩,⟨12,8,4⟩⟩
  returns := back
def tries (back : List String) : List Race := (List.range' 1 16).map fun s => (pit back).race [{start := {},skill := 40,aim := 0,patient := true}] 40 s
def saved (l : List Race) : Nat := l.countP fun r => !r.falls.isEmpty && !r.finished.isEmpty
-- All bots fall at least once. With the feather back they all cross the pit in the end, and most of them never cross it without.
#guard saved (tries ["feather"]) == 16 && saved (tries []) < 8 && (tries ["no such solid"]).map (·.falls.length) == (tries []).map (·.falls.length)
/-- A bridge of planks that break soon. A fall takes the bot back to the start. -/
def bridge (back : List String) : Trail where
  level := {solids := #[box "near" ⟨0,0,-0.5⟩ ⟨8,8,1⟩,box "far" ⟨20,0,-0.5⟩ ⟨8,8,1⟩] ++
    ((List.range 6).map fun k => {box s!"plank {k}" ⟨5+2*k.toFloat,0,-0.5⟩ ⟨2,8,1⟩ with breaks := some 0.25}).toArray}
  start := {}
  finish := ⟨⟨20,0,1⟩,⟨8,8,4⟩⟩
  returns := back
def crossed (back : List String) : Nat := (List.range' 1 16).countP fun s => !((bridge back).race [{start := {},skill := 40,aim := 0,patient := true}] 40 s).finished.isEmpty
#guard crossed ((List.range 6).map fun k => s!"plank {k}") == 16 && crossed [] < 16
def pitch : Trail := {level := {solids := #[box "grass" ⟨0,0,-0.5⟩ ⟨40,24,1⟩,box "rail n" ⟨0,12,1⟩ ⟨40,0.5,3⟩,box "rail s" ⟨0,-12,1⟩ ⟨40,0.5,3⟩,box "rail w" ⟨-20,0,1⟩ ⟨0.5,24,3⟩,box "rail e" ⟨20,0,1⟩ ⟨0.5,24,3⟩,
  {name := "ball",shape := .ball 1,at_ := ⟨0,0,1⟩,drive := .free 8 1000}]},start := {},finish := ⟨⟨0,0,-50⟩,⟨1,1,1⟩⟩}
def net (x : Float) : Zone := ⟨⟨x,0,1⟩,⟨3,10,4⟩⟩
def game (teams : List Nat) : Race := pitch.play (.goals "ball" #[net (-18),net 18] teams.toArray) (teams.zipIdx.map fun (t,i) => {start := ⟨if t = 0 then -9 else 9,2*i.toFloat-3,0⟩}) 40
#guard ((game [0,0]).nests[0]?).any (0 < ·) && ((game [0,0]).nests[1]?) == some 0
#guard ((game [1,1]).nests[1]?).any (0 < ·) && ((game [1,1]).nests[0]?) == some 0
def striker : Bot := {start := ⟨9,1,0⟩}
/-- The goals of team one in 48 rounds. Four rounds depend too much on chance. -/
def scored (g : Trail) (bots : List Bot) (teams : Array Nat) : Nat :=
  (((List.range' 1 48).map fun s => Task.spawn fun _ => ((g.play (.goals "ball" #[net (-18),net 18] teams) bots 40 s).nests[1]?).getD 0).map Task.get).sum
def keep_ (skill delay : Nat) : Bot := {start := ⟨-15,0,0⟩,keeper := true,skill,delay}
-- A keeper with quick decisions prevents a third of the goals.
#guard let n := scored pitch [striker,keep_ 0 1] #[1,0]; 0 < n && 3*n < 2*scored pitch [striker] #[1]
end GamelibTest.BlockoutRounds
