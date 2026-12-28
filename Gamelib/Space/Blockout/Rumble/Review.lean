import Gamelib.Core.Decimal
import Gamelib.Space.Blockout.Rumble
import Gamelib.Verification.Balance.Field

/-! Questions of a designer about the rounds of a brawl: length, reasons to leave, waiting, chains of knockouts, second chances, places and weapons. -/

namespace Gamelib.Blockout.Rumble

/-! ## One round -/

/-- For each seat the number of seats that did better. The winners have zero, fighters who are left at the end share a place, and a fighter who
left later has the better place. Members of one team share the place of the last one of them. -/
def Round.places (r : Round) : List Nat :=
  let seats := List.range r.side.size
  let left (i : Nat) : Float := ((r.out.find? (·.1 == i)).map (·.2.1)).getD 1e9
  let until_ (i : Nat) : Float := seats.foldl (fun m j => if r.side[j]? == r.side[i]? then max m (left j) else m) 0
  let times := seats.map fun i => if r.won.isSome && r.side[i]? == r.won then 2e9 else until_ i
  times.map fun t => times.countP (t < ·)

/-- The place of each seat with a label, for `Lab.outlast` and `Lab.uneven`. -/
def Round.table {A : Type} (r : Round) (label : Nat → A) : Lab.Table A := r.places.zipIdx.map fun (n,i) => (label i,n)

/-- Seconds from the exit of each fighter to the end of the round. -/
def Round.waits (r : Round) : List Float := r.out.map fun (_,t,_) => r.time - t

/-- Knockouts after which the fighter was still in the round `keep` seconds after the planned end of the sleep, and all knockouts that had this time before the end of the round. -/
def Round.revived (r : Round) (keep : Float := 3) : Nat × Nat :=
  let done := r.naps.filter fun n => n.until_ + keep ≤ r.time || r.out.any fun (i,t,_) => i == n.who && n.from_ ≤ t && t ≤ n.until_ + keep
  (done.countP fun n => !r.out.any fun (i,t,_) => i == n.who && n.from_ ≤ t && t ≤ n.until_ + keep,done.length)

/-- The longest chain of knockouts of one fighter, in which each one starts at most `within` seconds after the end of the last one. -/
def Round.chain (r : Round) (within : Float := 4) : Nat :=
  (List.range r.side.size).foldl (init := 0) fun m i =>
    let l := (r.naps.filter (·.who == i)).reverse
    (l.foldl (init := (0,m,(-1e9 : Float))) fun (n,m,last) (x : Nap) =>
      let n := if x.from_ - last ≤ within then n+1 else 1
      (n,max m n,x.until_)).2.1

/-- The winner was knocked out in this round. -/
def Round.rose (r : Round) : Bool := r.naps.any fun n => r.won.isSome && r.side[n.who]? == r.won

/-! ## Many rounds -/

/-- How often fighters left because of somebody else, because of the danger of the arena and by an own mistake. -/
structure Causes where
  beaten : Nat := 0
  danger : Nat := 0
  slip : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

def Causes.all (c : Causes) : Nat := c.beaten + c.danger + c.slip

def causes (l : List Round) : Causes :=
  (l.flatMap (·.out)).foldl (init := {}) fun c (_,_,x) => match x with
    | .beaten _ => {c with beaten := c.beaten+1}
    | .danger => {c with danger := c.danger+1}
    | .slip => {c with slip := c.slip+1}

/-- A time as whole seconds, for `Lab.quantile` and `Lab.within`. -/
def whole (x : Float) : Nat := x.round.toUInt64.toNat

/-- Whole seconds of all rounds. -/
def lengths (l : List Round) : List Nat := l.map fun r => whole r.time

/-- A share as an exact fraction. An empty total gives zero. -/
def share (part all : Nat) : Rat := (part : Rat)/all

/-- The share of knockouts from which a fighter came back. See `Round.revived`. -/
def revival (l : List Round) (keep : Float := 3) : Rat :=
  let (a,b) := l.foldl (init := (0,0)) fun (a,b) r => let (x,y) := r.revived keep; (a+x,b+y)
  share a b

/-- What one weapon did in all rounds: the number of owners, hits, knockouts and exits. -/
structure Yield where
  weapon : String
  owners : Nat := 0
  hits : Nat := 0
  naps : Nat := 0
  outs : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Collect the pickups by weapon. A weapon that nobody took is missing, so compare the names with your list. -/
def yields (l : List Round) : List Yield :=
  let all := l.flatMap (·.pickups)
  ((all.map (·.weapon)).eraseDups).map fun w =>
    (all.filter (·.weapon == w)).foldl (init := {weapon := w}) fun y p => {y with owners := y.owners+1,hits := y.hits+p.hits,naps := y.naps+p.naps,outs := y.outs+p.outs}

/-- Knockouts and exits for each owner. -/
def Yield.worth (y : Yield) : Rat := share (y.naps + y.outs) y.owners

/-! ## Before a round -/

inductive Issue where
  /-- The start has no ground, or it lies outside of the storm. -/
  | badStart (index : Nat)
  /-- Two starts are nearer than `gap`. -/
  | close (a b : Nat)
  /-- A weapon or an item lies at a place without ground. -/
  | badPlace (name : String)
  /-- Nothing ends a round in which two players avoid each other: no storm that closes completely before the time ends, no rising floor and no solids that vanish.
  A small circle that stays is not enough, because peaceful players can share it. -/
  | endless
  /-- One attacker alone can knock this fighter out again with this blow less than `relief` seconds after the end of a sleep. -/
  | chain (fighter blow : String)
  /-- An attack hits sooner than `react` after its start. -/
  | sudden (blow : String)
  /-- A number that must be greater than zero, a list that must not be empty or wind without a warning. -/
  | invalid (name : String)
  deriving Repr, BEq, DecidableEq

/-- List the problems that need no round. `team` holds the fighters. `endless` looks only for a storm, a rising floor and solids with `gone`. An arena with another
danger can also end its rounds, so play rounds and count those with `stalled`. -/
def issues (a : Rumble) (team : List Brawler) (gap : Float := 1.5) (react : Float := 0.2) (relief : Float := 3) : List Issue :=
  let g := a.level
  let scene := g.scene (Scene.fixed g) g.begin_
  let ground (p : Vec) : Bool := stands scene g.begin_ p
  let free (p : Vec) : Bool := a.storm.all fun s => s.ends.all fun c => (p - c).flat.length ≤ s.wide
  let starts := a.starts.toList.zipIdx
  let weapons := a.drops.map (·.weapon)
  let blows := (team.flatMap (·.blows) ++ weapons.map (·.blow)).eraseDups
  let ends := (a.storm.any fun s => s.narrow ≤ 0 && s.last + s.bear < a.time) || 0 < g.rise || g.solids.any (·.gone.isSome)
  let items := match a.goal with | .haul pile .. => pile | .last => []
  (starts.filter fun (p,_) => !ground p || !free p).map (.badStart ·.2) ++
  (starts.flatMap fun (p,i) => (starts.filter fun (q,j) => i < j && (p - q).length < gap).map fun (_,j) => .close i j) ++
  ((a.drops.filter fun d => !ground d.at_).map fun d => .badPlace d.weapon.name).eraseDups ++
  (if items.all ground then [] else [.badPlace "item"]) ++
  (if ends || a.goal matches .haul .. then [] else [.endless]) ++
  (team.flatMap fun f => (blows.filter fun b => a.sleep.shield + (b.toSleep (f.wits*a.sleep.wake)).2 < relief).map fun b => .chain f.name b.name).eraseDups ++
  (blows.filter (·.windup < react)).map (.sudden ·.name) ++
  (team.filter fun f => f.blows.isEmpty || !(0 < f.wits) || !(0 < f.strength) || !(0 < f.body.mass) || !(0 < f.body.speed)).map (.invalid ·.name) ++
  (if a.starts.size < 2 then [.invalid "starts"] else []) ++
  (if a.storm.any fun s => s.ends.isEmpty || s.last ≤ s.first || s.wide < s.narrow then [.invalid "storm"] else []) ++
  (if a.gusts.any fun w => w.warn ≤ 0 || w.every ≤ w.lasts then [.invalid "wind"] else [])

end Gamelib.Blockout.Rumble
