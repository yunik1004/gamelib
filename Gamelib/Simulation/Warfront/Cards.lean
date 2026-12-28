import Gamelib.Simulation.Warfront.Battle
import Gamelib.Verification.Balance.Sample

/-! Lane battles with cards: a deck, a hand, points that come back with time, places on the own part of the field, towers and a time limit.

A card puts bodies on the field. A spell is a body too: a kind with a short `life`, a layer that no attack hits and a power with the moment `always`. So the report counts its damage like all other damage. -/

namespace Gamelib.Warfront
open Lab (Dice Player Mind)

/-- A card. `price` counts points. `puts` lists kinds and numbers of bodies, which appear `delay` ticks after the play. With `anywhere` the place can be on the whole field, as for most spells. -/
structure Card where
  name : String
  price : Nat
  puts : List (String × Nat)
  delay : Nat := 0
  anywhere : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The rules of a lane battle.
* A deck goes round: a played card returns after all cards that wait. A hand holds `hand` cards.
* A side starts with `start` points, holds up to `most`, and gets one after each `every` ticks. An entry of `rushes` changes `every` from its tick on.
* `starts` lists the buildings of the first side. The second side gets the same ones after a half turn. A side plays its cards at most `reach` centimeters from its own edge of the width.
* A side that loses all bodies of the kinds in `cores` loses the game. At the tick `ends`, the side with more bodies of the kinds in `towers` wins. With equal numbers the game goes on for `extra` ticks until a tower falls. Then the greater sum of the health of the towers wins. -/
structure Cards where
  cards : Array Card
  hand : Nat := 4
  start : Nat := 5
  most : Nat := 10
  every : Nat := 28
  rushes : List (Nat × Nat) := []
  starts : List (String × Spot)
  reach : Nat
  cores : List String
  towers : List String
  ends : Nat := 1800
  extra : Nat := 600
  deriving Repr, DecidableEq, Inhabited

namespace Cards

/-- The cards of one side: the hand comes first, and the rest waits. -/
structure Hand where
  deck : Array Nat
  points : Nat
  part : Nat := 0
  played : List (String × Nat) := []
  /-- Points that were lost because the side had the most already. -/
  wasted : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Bodies that appear later. -/
structure Coming where
  time : Nat
  side : Nat
  card : Nat
  at_ : Spot
  deriving Repr, DecidableEq, Inhabited

structure State where
  world : World
  hands : Array Hand
  coming : List Coming := []
  deriving Inhabited

/-- What a side sees. `cards` are the positions of the cards in its hand. The whole field is open, and `foe` counts the cards that the other side has played. -/
structure View where
  side : Nat
  time : Nat
  own : Array Body
  foes : Array Body
  cards : Array Nat
  points : Nat
  foe : List (String × Nat)
  deriving Inhabited

/-- Play a card of the hand at a place. -/
structure Move where
  slot : Nat
  at_ : Spot
  deriving Repr, DecidableEq, Inhabited

/-- The rules with a field, ready to play. -/
structure Game where
  war : War
  cards : Cards
  every : Nat := 5
  deriving Inhabited

def on (c : Cards) (r : Rules) (g : Ground) (every : Nat := 5) : Game := {war := r.on g,cards := {c with cards := c.cards.map fun x => {x with price := max 0 x.price,puts := x.puts.map fun p => (p.1,max 0 p.2)}},every := max 1 every}

namespace Game
variable (g : Game)
def card (i : Nat) : Card := g.cards.cards.getD i default
/-- The positions of the cards with these names. -/
def deck (names : List String) : Array Nat := (names.filterMap fun n => g.cards.cards.findIdx? (·.name == n)).toArray

/-- Start with two decks. The dice mix each of them. -/
def begin_ (decks : Array (List String)) (dice : Dice := .ofSeed 0) : State := Id.run do
  let mut world := g.war.empty 2 dice
  for (k,p) in g.cards.starts do
    world := (g.war.add world (g.war.rules.kind k) 0 p).1
    world := (g.war.add world (g.war.rules.kind k) 1 (g.war.ground.turned p)).1
  let mut dice := dice
  let mut hands := #[]
  for d in decks do
    let (l,next) := dice.shuffle (g.deck d)
    dice := next
    hands := hands.push {deck := l,points := g.cards.start}
  return {world := {world with dice},hands}

/-- The side can play at this place. -/
def allows (side : Nat) (c : Card) (at_ : Spot) : Bool :=
  let x := if side = 0 then at_.1 else g.war.ground.wide-at_.1
  g.war.ground.inside at_ && (c.anywhere || (x ≤ g.cards.reach && g.war.open_ at_))

/-- The nearest lane of a place. -/
def lane (at_ : Spot) : Nat :=
  let far (l : Array Spot) : Nat := ((l.toList.zip (l.toList.drop 1)).map fun (a,b) => a.far at_+at_.far b-a.far b).foldl min (10^9)
  (g.war.ground.lanes.toList.zipIdx.foldl (fun (best : Nat × Nat) (l,i) => let d := far l; if d < best.1 then (d,i) else best) (10^9+1,0)).2

/-- The bodies of a card enter. Without a lane they walk to the middle of the edge of the foe. -/
private def enter (w : World) (c : Coming) : World :=
  let order (p : Spot) : Order := if g.war.ground.lanes.isEmpty then .push (if c.side = 0 then g.war.ground.wide else 0,g.war.ground.deep/2) else .lane (g.lane p) (c.side = 1)
  (g.card c.card).puts.foldl (fun w (name,n) =>
    let k := g.war.rules.kind name
    let still := (g.war.kind k).speed = 0
    let gap : Int := 2*(g.war.kind k).radius+4
    let row := if n ≤ 3 then n else 3
    (List.range n).foldl (fun w i =>
      let dx : Int := -((i/row : Nat) : Int)*gap
      let dy : Int := (2*((i%row : Nat) : Int)-(row-1 : Nat))*gap/2
      let p : Spot := if c.side = 0 then (c.at_.1+dx,c.at_.2+dy) else (c.at_.1-dx,c.at_.2-dy)
      (g.war.add w k c.side p (if still then .push p else order p)).1) w) w

/-- Play a card. A wrong slot, a price above the points and a closed place change nothing. -/
def obey (s : State) (side : Nat) (m : Move) : State :=
  match s.hands[side]? with
  | none => s
  | some h =>
    if g.cards.hand ≤ m.slot then s else
    match h.deck[m.slot]? with
    | none => s
    | some i =>
      let c := g.card i
      if h.points < c.price || !g.allows side c m.at_ then s else
      -- The next card takes the slot, and the played one goes to the end.
      let deck := if h.deck.size ≤ g.cards.hand then h.deck else ((h.deck.setIfInBounds m.slot (h.deck.getD g.cards.hand 0)).eraseIdxIfInBounds g.cards.hand).push i
      let played := if (h.played.lookup c.name).isSome then h.played.map fun x => if x.1 == c.name then (x.1,x.2+1) else x else (c.name,1) :: h.played
      {s with hands := s.hands.setIfInBounds side {h with deck,points := h.points-c.price,played},coming := s.coming ++ [{time := s.world.time+c.delay+1,side,card := i,at_ := m.at_}]}

/-- One tick: points come, cards enter and the battle goes on. -/
def tick (s : State) : State :=
  let t := s.world.time+1
  let every := max 1 ((g.cards.rushes.filter (·.1 ≤ t)).foldl (fun _ x => x.2) g.cards.every)
  let hands := s.hands.map fun h => if h.part+1 < every then {h with part := h.part+1} else
    if h.points < g.cards.most then {h with part := 0,points := h.points+1} else {h with part := 0,wasted := h.wasted+1}
  let (now,later) := s.coming.partition (·.time ≤ t)
  {world := g.war.tick (now.foldl g.enter s.world),hands,coming := later}
def run : Nat → State → State
  | 0,s => s
  | n+1,s => run n (g.tick s)

private def standing (s : State) (side : Nat) (l : List String) : List Body := s.world.bodies.toList.filter fun b => b.side = side && l.contains (g.war.nameOf b)
def over (s : State) : Option (List Nat) :=
  let left (l : List String) (i : Nat) := (g.standing s i l).length
  let better (a b : Nat) : Option (List Nat) := if a = b then none else some [if b < a then 0 else 1]
  let (a,b) := (left g.cards.cores 0,left g.cards.cores 1)
  if a = 0 || b = 0 then some (if a = b then [] else if b = 0 then [0] else [1]) else
  if s.world.time < g.cards.ends then none else
  match better (left g.cards.towers 0) (left g.cards.towers 1) with
  | some l => some l
  | none => if s.world.time < g.cards.ends+g.cards.extra then none else
    let health (i : Nat) := ((g.standing s i g.cards.towers).map (·.health)).sum
    some ((better (health 0) (health 1)).getD [])

def view (side : Nat) (s : State) : View :=
  let h := s.hands.getD side default
  {side,time := s.world.time,own := s.world.bodies.filter (·.side = side),foes := s.world.bodies.filter (·.side != side),cards := h.deck.extract 0 g.cards.hand,points := h.points,foe := (s.hands.getD (1-side) default).played}

/-- The game for players. A player can play one card at each moment. -/
def contest : Contest State Move View where
  war := g.war
  world := (·.world)
  view := g.view
  over := g.over
  used s i := (s.hands.getD i default).played
  step s moves := g.run g.every ((List.range moves.size).foldl (fun s i => match moves.getD i none with | some m => g.obey s i m | none => s) s)
  -- The health of the towers and the armies show who leads.
  worth s i := ((g.standing s i (g.cards.cores ++ g.cards.towers)).map fun b => b.health).sum
end Game

/-! ## Players -/

/-- A computer player for any deck. It rates each card of its hand at some places of each lane.
* `noise` adds a random part to each rating, in percent of the points of a full hand. `slack` is the percent of moments without an action.
* The player keeps its points until it has `patience` of them, except for a defense.
* A `wise` player knows which kind beats which one. Others look only at prices. -/
structure Dealer where
  name : String := "dealer"
  noise : Nat := 0
  slack : Nat := 0
  patience : Nat := 8
  wise : Bool := true
  deriving Repr, DecidableEq, Inhabited

namespace Dealer

/-- Health that a crowd of `n` bodies of one kind takes from a crowd of `m` in 100 ticks. Range and walking do not count. -/
def bite (g : War) (a n b m : Nat) : Nat := match (g.weapons.getD a #[]).find? fun x => 0 < x.pass.getD b 0 with
  | none => 0
  | some x =>
    let hit := max 1 (x.damage*x.pass.getD b 0/100-(g.kind b).plate)
    let many := if 0 < x.splash then min m (1+x.splash/(max 1 (g.kind b).radius)) else min m x.count
    n*hit*many*100/max 1 x.every
/-- How well one group stands against another one of any size: 500 is even, and 1000 is a win without a loss. The estimate compares the time that each group needs for the other one. -/
def edge (g : War) (a n b m : Nat) : Nat :=
  let x := bite g a n b m*(n*(g.kind a).health)
  let y := bite g b m a n*(m*(g.kind b).health)
  if x+y = 0 then 500 else 1000*x/(x+y)

/-- The spell radius and the damage of a card, or `none` for a card that brings units or buildings. -/
def spell? (g : Game) (c : Card) : Option (Nat × Nat × String) := c.puts.findSome? fun (k,_) =>
  let k := g.war.kind (g.war.rules.kind k)
  if k.life = 0 || 30 < k.life then none else k.powers.toList.findSome? fun p => p.acts.findSome? fun a => match a with | .hurt d h (.foes r) => some (r,d,h) | _ => none

/-- All ratings of the player: a move and its value in points times 100. A value below zero is not worth a card. -/
def ratings (d : Dealer) (g : Game) (v : View) : List (Move × Int) := Id.run do
  let w := g.war
  let turn (p : Spot) : Spot := if v.side = 0 then p else w.ground.turned p
  let along (b : Body) : Int := (turn b.at_).1
  let walks (b : Body) := 0 < (w.kind b.kind).speed
  let mut out := []
  let lanes := max 1 w.ground.lanes.size
  let price (b : Body) : Int := 100*w.worthOf b
  let half : Int := w.ground.wide/2
  let foes := v.foes.toList.filter walks
  let own := v.own.toList.filter walks
  for slot in [0:v.cards.size] do
    let some i := v.cards[slot]? | continue
    let c := g.card i
    if v.points < c.price then continue
    if let some (r,damage,harm) := spell? g c then
      -- A spell goes where it takes the most.
      for f in v.foes do
        let gain := v.foes.foldl (fun (n : Int) o => if o.at_.within f.at_ r then
            let k := w.kind o.kind
            let hit := damage*w.rules.passes harm k.hide/100-k.plate
            if 0 < k.speed then n+price o*(min hit o.health : Nat)/max 1 o.health else n+(100*hit/max 1 o.health : Nat)*2
          else n) 0
        if c.anywhere || g.allows v.side c f.at_ then out := ({slot,at_ := f.at_},gain-100*c.price) :: out
      continue
    let some (name,n) := c.puts[0]? | continue
    let k := w.rules.kind name
    let kind := w.kind k
    for lane in [0:lanes] do
      let way := w.ground.way lane (v.side = 1)
      let inLane (b : Body) := lanes = 1 || g.lane b.at_ = lane
      let threat := foes.filter fun b => inLane b && along b < half+300
      let guards := own.filter fun b => inLane b && along b < half+300
      let spot (x : Int) : Spot := -- The place of the lane at this distance from the own edge.
        let l := (way.map turn).toList
        let y := match (l.zip (l.drop 1)).find? fun (a,b) => a.1 ≤ x && x ≤ b.1 with | some (a,b) => a.2+(b.2-a.2)*(x-a.1)/max 1 (b.1-a.1) | none => (l.getLast?).elim (w.ground.deep/2 : Int) (·.2)
        turn (x,y)
      if !threat.isEmpty then
        let need := (threat.map price).sum-(guards.map price).sum
        let front := (threat.map along).foldl min (w.ground.wide : Int)
        let main := (threat.foldl (fun (best : Option Body) b => if best.all fun o => w.worthOf o < w.worthOf b then some b else best) none)
        let good : Nat := match main with | some b => if d.wise then edge w k n b.kind (threat.countP (·.kind = b.kind)) else 500 | none => 500
        if 0 < need then
          let x := max 100 (min (g.cards.reach : Int) (front-if 200 < (kind.attacks.foldl (fun n a => max n a.range) 0) then 350 else 120))
          out := ({slot,at_ := spot x},min need (300*c.price)*good/500-60*c.price) :: out
      if (d.patience ≤ v.points || g.cards.most ≤ v.points) && 0 < kind.speed then
        -- Attack behind own units, or with the unit that lives the longest.
        let friends := own.filter inLane
        let front := (friends.map along).foldl max 0
        let shoots := 200 < kind.attacks.foldl (fun n a => max n a.range) 0
        let help := if friends.isEmpty then (if shoots then 0 else 60) else 120
        let weak := (v.foes.toList.filter fun b => !walks b && inLane b).map fun b => 100*b.health/max 1 b.full
        let push := 100-weak.foldl min 100
        let against := match (foes.filter inLane)[0]? with | some b => if d.wise then edge w k n b.kind 1/10 else 50 | none => 50
        let x := if friends.isEmpty then (g.cards.reach : Int)/3 else max 100 (min (g.cards.reach : Int) (front-150))
        out := ({slot,at_ := spot x},(help+push/2+against : Nat)+10*(v.points : Int)-20*(c.price : Int)) :: out
  return out

def player (d : Dealer) (g : Game) (late : Nat := 0) : Player View Move := {name := d.name,late,choose := fun v mind => Id.run do
  let (k,m) := mind.roll 100
  let mut mind := m
  if k < d.slack then return (none,mind)
  let mut best : Option (Move × Int) := none
  for (m,x) in d.ratings g v do
    let (r,next) := mind.roll (max 1 (d.noise*g.cards.most*2))
    mind := next
    let x := x+r-(d.noise*g.cards.most : Nat)
    if 0 < x && best.all (·.2 < x) then best := some (m,x)
  return (best.map (·.1),mind)}
end Dealer

/-! ## Mistakes in the data -/

inductive Issue where
  | battle (issue : Warfront.Issue)
  | unknown (at_ word : String)
  | twice (card : String)
  /-- The card costs more points than a side can hold. -/
  | price (card : String)
  /-- The card puts nothing on the field. -/
  | nothing (card : String)
  /-- A deck without more cards than the hand never changes its hand. -/
  | small (deck : Nat)
  /-- Points never come. -/
  | dry
  /-- A side has no core, so the game is over at once. -/
  | core
  /-- No card stands in a deck. -/
  | unused (card : String)
  /-- A place of the first building lies in a rock or outside of the field, or the reach is zero. -/
  | place (at_ : Spot)
  deriving Repr, DecidableEq

def Game.issues (g : Game) (decks : List (List String)) : List Issue :=
  let c := g.cards
  let kinds := g.war.rules.kinds.toList.map (·.name)
  let cards := c.cards.toList
  let names := cards.map (·.name)
  let words (at_ : String) (l known : List String) : List Issue := (l.filter (!known.contains ·)).map (.unknown at_)
  g.war.rules.issues.map .battle ++ (g.war.ground.issues g.war.rules).map .battle ++
  (cards.flatMap fun x => words x.name (x.puts.map (·.1)) kinds) ++ words "starts" (c.starts.map (·.1)) kinds ++ words "cores" c.cores kinds ++ words "towers" c.towers kinds ++ (decks.flatMap fun d => words "deck" d names) ++
  (names.filter fun n => 1 < names.count n).eraseDups.map .twice ++ (cards.filter (c.most < ·.price)).map (.price ·.name) ++ (cards.filter fun x => (x.puts.map (·.2)).sum = 0).map (.nothing ·.name) ++
  (decks.zipIdx.filter fun (d,_) => d.length ≤ c.hand).map (.small ·.2) ++ (if c.every = 0 || c.most = 0 then [.dry] else []) ++ (if c.starts.any fun x => c.cores.contains x.1 then [] else [.core]) ++
  (names.filter fun n => !decks.any (·.contains n)).map .unused ++ (c.starts.filter fun x => !g.war.open_ x.2).map (.place ·.2) ++ if c.reach = 0 then [.place (0,0)] else []

end Cards
end Gamelib.Warfront
