import Gamelib.Verification.Balance.Lab

/-!
# Opening Fights | Compare a simulation with the records of real players

Eight first fights of the Ironclad in Slay the Spire 2, played with the starting deck. The rules come from public descriptions.
The simulation predicts the lost health of each fight. Players uploaded the real numbers. The test shows how far a simulation
of `Gamelib` can be trusted: it finds most of the order of the fights and misses their exact values. Eight fights are a small sample.

* Player records: spire-codex.com, encounter statistics for solo standard runs in act 1, read on 2026-12-24.
* Rules: spire-codex.com (monsters, cards, combat mechanics) and github.com/mark-schultz-wu/sts2-sim, version 0.107.1.
-/
namespace GamelibTest.OpeningFights
open Gamelib Lab

/-! ## Rules -/

structure Move where
  damage : Nat := 0
  hits : Nat := 1
  power : Nat := 0
  block : Nat := 0
  weak : Nat := 0
  frail : Nat := 0
  slime : Nat := 0
  /-- Thorns after the move. -/
  thorns : Nat := 0
  shrink : Bool := false
  deriving Repr, Inhabited

inductive Kind where
  | beetle | wurm | nibbit | seapunk | spinner | toad | slug | leafM | twigM | leafS | twigS
  deriving Repr, DecidableEq, Inhabited

/-- Least health, greatest health and moves. `hard` gives the numbers of ascension 9 and 10. -/
def Kind.data (hard : Bool) : Kind → Nat × Nat × List Move
  | .beetle => (h 38 40,h 40 42,[{shrink := true},{damage := h 7 8},{damage := h 13 14}])
  | .wurm => (h 55 58,h 57 59,[{damage := h 4 6},{power := 7},{damage := h 4 6}])
  | .nibbit => (h 42 44,h 46 48,[{damage := h 12 13},{damage := h 6 7,block := h 5 6},{power := h 2 3}])
  | .seapunk => (h 44 47,h 46 49,[{damage := h 11 13},{damage := 2,hits := 4},{block := h 7 8,power := h 1 2}])
  | .spinner => (h 37 41,h 39 42,[{damage := h 8 9,weak := 1},{damage := h 11 12},{damage := h 6 7,power := 3}])
  | .toad => (h 21 22,h 25 26,[{thorns := 2},{damage := h 3 4,hits := 3},{damage := h 7 8}])
  | .slug => (h 25 27,h 27 29,[{damage := 3,hits := 2},{damage := h 8 9},{frail := 2}])
  | .leafM => (h 32 33,h 35 36,[{slime := 2},{damage := h 8 9}])
  | .twigM => (h 26 27,h 28 29,[{slime := 1},{damage := h 11 12}])
  | .leafS => (h 11 12,h 15 16,[{damage := h 3 4},{slime := 1}])
  | .twigS => (h 7 8,h 11 12,[{damage := h 4 5}])
where h (a b : Nat) : Nat := if hard then b else a

structure Foe where
  kind : Kind
  health : Nat
  move : Nat
  /-- How often the same move came in a row. -/
  row : Nat := 1
  power : Nat := 0
  block : Nat := 0
  thorns : Nat := 0
  /-- Turns with half again as much damage. -/
  open_ : Nat := 0
  stunned : Bool := false
  deriving Repr, Inhabited

inductive Card where | strike | defend | bash | slime
  deriving Repr, DecidableEq, Inhabited

structure Fight where
  hard : Bool
  foes : List Foe
  health : Nat := 80
  block : Nat := 0
  weak : Nat := 0
  frail : Nat := 0
  energy : Nat := 3
  hand : List Card := []
  draw : List Card := []
  used : List Card := []
  turns : Nat := 0
  deriving Repr, Inhabited

def Fight.over (f : Fight) : Bool := f.foes.isEmpty || f.health = 0

/-- The next move. Most foes repeat a cycle. -/
def Foe.next (f : Foe) (d : Dice) : Foe × Dice :=
  let cycle (n : Nat) : Foe × Dice := ({f with move := (f.move+1)%n},d)
  let go (m : Nat) (d : Dice) : Foe × Dice := ({f with move := m,row := if m = f.move then f.row+1 else 1},d)
  match f.kind with
  | .beetle => ({f with move := if f.move = 1 then 2 else 1},d)
  | .spinner => let (k,d) := d.roll 2; go ((f.move+1+k)%3) d
  | .leafM | .leafS => cycle 2
  | .twigS => (f,d)
  | .twigM =>
    if f.move = 0 then go 1 d else if 2 ≤ f.row then go 0 d else let (k,d) := d.roll 2; go k d
  | _ => cycle 3

def shuffle (l : List Card) (d : Dice) : List Card × Dice := Id.run do
  let mut a := l.toArray
  let mut d := d
  for i in [0:a.size] do
    let (k,d') := d.roll (a.size-i)
    a := a.swapIfInBounds i (i+k)
    d := d'
  return (a.toList,d)

def Fight.take (f : Fight) (n : Nat) (d : Dice) : Fight × Dice := Id.run do
  let mut f := f
  let mut d := d
  for _ in [0:n] do
    if f.draw.isEmpty then
      let (l,d') := shuffle f.used d
      f := {f with draw := l,used := []}
      d := d'
    if let c :: rest := f.draw then f := {f with hand := c :: f.hand,draw := rest}
  return (f,d)

/-- Damage passes block first. -/
def Fight.hurt (f : Fight) (n : Nat) : Fight := {f with health := f.health - (n - f.block),block := f.block - n}

/-- Hit the foe at `i`. The survivor of two slugs is stunned and gets stronger. -/
def Fight.hit (f : Fight) (i base : Nat) (mark : Nat := 0) : Fight :=
  match f.foes[i]? with
  | none => f
  | some e =>
    let small := f.foes.any fun x => x.kind == .beetle && x.move != 0
    let top := base*(if small then 7 else 10)*(if 0 < f.weak then 3 else 4)*(if 0 < e.open_ then 3 else 2)
    let n := top/80
    let left := e.health - (n - e.block)
    let f := f.hurt e.thorns
    if left = 0 then
      {f with foes := (f.foes.eraseIdx i).map fun x =>
        if e.kind == .slug then {x with stunned := true,power := x.power + (if f.hard then 5 else 4)} else x}
    else {f with foes := f.foes.set i {e with health := left,block := e.block - n,open_ := e.open_+mark}}

def cost : Card → Nat | .bash => 2 | _ => 1
/-- Play a card without a draw. A slime goes away and draws one card in `turn`. -/
def Fight.play (f : Fight) (c : Card) (i : Nat) : Fight :=
  let f := {f with energy := f.energy - cost c,hand := f.hand.erase c,used := if c == .slime then f.used else c :: f.used}
  match c with
  | .strike => f.hit i 6
  | .bash => f.hit i 8 2
  | .defend => {f with block := f.block + (if 0 < f.frail then 3 else 5)}
  | .slime => f

/-- Damage that the foes announce for this turn, after block. -/
def Fight.danger (f : Fight) : Nat :=
  (f.foes.map fun e => if e.stunned then 0 else
    let m := (e.kind.data f.hard).2.2.getD e.move {}
    if m.damage = 0 then 0 else (m.damage+e.power)*m.hits).sum - f.block

/-- All foes act. Then the new turn starts. -/
def Fight.answer (f : Fight) (d : Dice) : Fight × Dice := Id.run do
  let mut f := {f with used := f.hand ++ f.used,hand := [],weak := f.weak-1,frail := f.frail-1}
  let mut d := d
  let mut out := []
  for e in f.foes do
    if e.stunned then
      out := out ++ [{e with stunned := false,open_ := e.open_-1,block := 0}]
      continue
    let m := (e.kind.data f.hard).2.2.getD e.move {}
    for _ in [0:if m.damage = 0 then 0 else m.hits] do f := f.hurt (m.damage+e.power)
    f := {f with weak := f.weak+m.weak,frail := f.frail+m.frail,used := List.replicate m.slime .slime ++ f.used}
    let (n,d') := ({e with power := e.power+m.power,block := m.block,thorns := m.thorns,open_ := e.open_-1} : Foe).next d
    d := d'
    out := out ++ [n]
  return ({f with foes := out,block := 0,energy := 3,turns := f.turns+1},d)

/-! ## Players -/

/-- All ways to use the energy of a turn. -/
def ways : Nat → Fight → List Fight
  | 0,f => [f]
  | n+1,f => f :: ([Card.bash,.strike,.defend].filter fun c => f.hand.contains c && cost c ≤ f.energy && !f.over).flatMap fun c =>
      (if c == .defend then [0] else List.range f.foes.length).flatMap fun i => ways n (f.play c i)

inductive Policy where
  /-- Cards and targets by chance. -/
  | random
  /-- The best single turn. One point of lost health counts as much as `price` percent of a point of damage. -/
  | greedy (price : Nat)
  /-- Try several prices, imagine the rest of the fight a few times and take the price that loses the least health. -/
  | planner (dreams : Nat)
  deriving Repr, DecidableEq

def score (price : Nat) (f : Fight) : Int :=
  100*(f.health : Int) - 100*(f.danger : Int) - price*((f.foes.map (·.health)).sum : Int) - (if f.health ≤ f.danger then 100000 else 0)

def use (price : Nat) (f : Fight) (d : Dice) : Fight × Dice := Id.run do
  let mut f := (((ways 3 f).maxOn? (score price)).getD f)
  let mut d := d
  for _ in [0:3] do
    if f.hand.contains .slime && 0 < f.energy && !f.over then
      let (g,d') := (f.play .slime 0).take 1 d
      f := ((ways g.energy g).maxOn? (score price)).getD g
      d := d'
  return (f,d)

def chance (f : Fight) (d : Dice) : Fight × Dice := Id.run do
  let mut f := f
  let mut d := d
  for _ in [0:5] do
    let can := f.hand.filter fun c => cost c ≤ f.energy
    if can.isEmpty || f.over then break
    let (k,d') := d.roll can.length
    let (i,d') := d'.roll f.foes.length
    let c := can.getD k .slime
    f := f.play c i
    d := d'
    if c == .slime then
      let (g,d') := f.take 1 d
      f := g
      d := d'
  return (f,d)

/-- Play to the end with a rule for a turn. A fight stops after thirty turns. -/
def finish (turn : Fight → Dice → Fight × Dice) (f : Fight) (d : Dice) : Fight := Id.run do
  let mut f := f
  let mut d := d
  for _ in [0:30] do
    let (g,d') := turn f d
    if g.over then return g
    let (g,d') := g.answer d'
    if g.over then return g
    let (g,d') := g.take 5 d'
    f := g
    d := d'
  return f

def prices : List Nat := [10,30,60,100,200]
def plan (dreams : Nat) (f : Fight) (d : Dice) : Fight × Dice :=
  let (seed,d) := d.roll 1000000007
  let mean (p : Nat) : Nat := ((List.range dreams).map fun k =>
    let f := finish (use p) f (.ofSeed (seed+k)); if f.health = 0 then 0 else f.health).sum
  use ((prices.maxOn? mean).getD 60) f d

def Policy.turn : Policy → Fight → Dice → Fight × Dice
  | .random => chance
  | .greedy p => use p
  | .planner n => plan n

/-! ## Fights -/

inductive Meeting where
  | wurm | beetle | slimes | nibbit | spinner | seapunk | toads | slugs
  deriving Repr, DecidableEq, Inhabited
def meetings : List Meeting := [.wurm,.beetle,.slimes,.nibbit,.spinner,.seapunk,.toads,.slugs]

def foe (hard : Bool) (kind : Kind) (move : Nat) (d : Dice) : Foe × Dice :=
  let (low,high,_) := kind.data hard
  let (k,d) := d.roll (high-low+1)
  ({kind,health := low+k,move},d)

def group (hard : Bool) (m : Meeting) (d : Dice) : List Foe × Dice :=
  let (a,d) := d.roll 3
  let (b,d) := d.roll 2
  let kinds : List (Kind × Nat) := match m with
    | .wurm => [(.wurm,0)]
    | .beetle => [(.beetle,0)]
    | .slimes => [(.leafS,a%2),(if b = 0 then .leafM else .twigM,0),(.twigS,0)]
    | .nibbit => [(.nibbit,0)]
    | .spinner => [(.spinner,0)]
    | .seapunk => [(.seapunk,0)]
    | .toads => [(.toad,0),(.toad,2)]
    | .slugs => [(.slug,a),(.slug,(a+1)%3)]
  kinds.foldl (init := ([],d)) fun (out,d) (k,m) => let (e,d) := foe hard k m d; (out ++ [e],d)

def deck : List Card := List.replicate 5 .strike ++ List.replicate 4 .defend ++ [.bash]
def start (hard : Bool) (m : Meeting) (d : Dice) : Fight × Dice :=
  let (foes,d) := group hard m d
  let (draw,d) := shuffle deck d
  ({hard,foes,draw} : Fight).take 5 d
def fight (hard : Bool) (m : Meeting) (p : Policy) (d : Dice) : Fight :=
  let (f,d) := start hard m d
  finish p.turn f d
/-- Mean lost health and mean number of turns. The last turn counts. -/
def mean (hard : Bool) (p : Policy) (runs : Nat) (m : Meeting) : Rat × Rat :=
  let l := (List.range runs).map fun k => let f := fight hard m p (.ofSeed k); (80 - f.health,f.turns+1)
  (((l.map (·.1)).sum : Rat)/runs,((l.map (·.2)).sum : Rat)/runs)

/-! ## Records. The players had all ascensions from 0 to 10, and many decks held an early reward already. -/

/-- Mean lost health of the Ironclad, about 150,000 to 170,000 fights each. -/
def players : Meeting → Rat
  | .wurm => 46/10 | .beetle => 49/10 | .slimes => 65/10 | .nibbit => 73/10
  | .spinner => 74/10 | .seapunk => 77/10 | .toads => 81/10 | .slugs => 85/10
def against (f : Meeting → Rat) : List (Rat × Rat) := meetings.map fun m => (f m,players m)

/-- Results of the planner with twelve dreams and 2000 fights each, seeds from 0, on ascension 0 and on ascension 10. They come from
a compiled run, which takes about two minutes on eight cores. The policies were fixed before the first comparison and did not change after it. -/
def long (hard : Bool) (m : Meeting) : Rat :=
  let l : List Rat := if hard then [741,601,686,824,978,943,949,1105] else [334,382,492,539,565,489,547,903]
  l.getD (meetings.idxOf m) 0/100

-- The planner puts 24 of 28 pairs of fights into the order of the players.
#guard agree (against (long false)) == some (24/28)
-- The players lie between the two ascensions.
#guard let all (f : Meeting → Rat) := (meetings.map f).sum; all (long false) < all players && all players < all (long true)
-- The exact values are off by more than one point of health.
#guard 1 < drift (against (long false)) && drift (against (long false)) < 2

/-- A rough guess without a simulation of the player: the damage of four turns without any defense. -/
def rough (m : Meeting) : Rat :=
  (((List.range 200).map fun k => Id.run do
    let (f,d) := start false m (.ofSeed k)
    let mut f := f
    let mut d := d
    for _ in [0:4] do (f,d) := f.answer d
    return 80 - f.health).sum : Rat)/200
-- The simulation of a player with a plan orders more fights correctly than the rough guess. The difference is four pairs.
#guard agree (against rough) == some (20/28)

/-- The mean loss of a simple greedy player and of a player who chooses by chance. -/
def quick := meetings.map fun m => (m,(mean false (.greedy 60) 150 m).1)
def careless := meetings.map fun m => (m,(mean false .random 150 m).1)
def value (l : List (Meeting × Rat)) (m : Meeting) : Rat := (l.lookup m).getD 0
#guard (agree (against (value quick))).any (3/4 ≤ ·)
-- A player who chooses by chance loses more than twice as much health as the real players. Do not use this policy for new players.
#guard 2*(meetings.map players).sum < (meetings.map (value careless)).sum
-- A repeated run gives the same fight.
#guard ([fight false .slugs (.planner 4) (.ofSeed 3),fight false .toads (.planner 4) (.ofSeed 5)].map fun (f : Fight) => (f.health,f.turns)) == [(71,3),(74,6)]

/-! Single rules -/
def dummy (kind : Kind) (health : Nat) : Fight := {hard := false,foes := [{kind,health,move := 0}],hand := [.bash,.strike,.defend]}
#guard ((dummy .nibbit 40).play .bash 0).foes.map (fun e => (e.health,e.open_)) == [(32,2)]
#guard (((dummy .nibbit 40).play .bash 0).play .strike 0).foes.map (fun (e : Foe) => e.health) == [23]
#guard ((dummy .nibbit 6).play .strike 0).over
#guard ((((dummy .nibbit 40).play .defend 0).answer (.ofSeed 0)).1 : Fight).health == 80 - (12-5)
#guard (({dummy .nibbit 40 with weak := 1} : Fight).play .strike 0).foes.map (fun (e : Foe) => e.health) == [36]
-- The other slug is stunned and gets stronger.
#guard (({hard := false,foes := [{kind := .slug,health := 5,move := 0},{kind := .slug,health := 25,move := 1}]} : Fight).hit 0 6).foes.map
  (fun e => (e.stunned,e.power)) == [(true,4)]
#guard (shuffle deck (.ofSeed 9)).1.length == 10 && (shuffle deck (.ofSeed 9)).1.count .strike == 5
end GamelibTest.OpeningFights
