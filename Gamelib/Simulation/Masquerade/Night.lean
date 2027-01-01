import Gamelib.Core.Decimal
import Gamelib.Simulation.Masquerade.Basic

/-! Nights of a game with secret roles: actions in their order, blocks, protection, investigations and exchanged cards.

`resolve` plays one night for any cards. The real night uses the choices of the players. In a game that moves cards, each player also imagines the same night for each possible world, with choices by
chance for all other seats, and keeps the worlds that give the own results. -/

namespace Gamelib.Masquerade
open Lab

/-! ## What a computer player thinks -/

/-- One of the entries with the greatest value, by chance. -/
def pickBest (l : List Nat) (value : Nat → Nat) (dice : Dice) : Option Nat × Dice :=
  let top := l.foldl (fun m i => max m (value i)) 0
  let best := l.filter fun i => value i == top
  let (k,dice) := dice.roll best.length
  (best[k]?,dice)

theorem pickBest_mem {l : List Nat} {value : Nat → Nat} {dice : Dice} {i : Nat} (h : (pickBest l value dice).1 = some i) : i ∈ l := by
  simp only [pickBest] at h
  exact (List.mem_filter.mp (List.mem_of_getElem? h)).1

/-- The mean value of some seats. -/
def meanOf (l : List Nat) (value : Array Nat) : Nat := (l.map (value.getD · 0)).sum/max 1 l.length

namespace View
variable (b : Book) (v : View)

/-- All living seats without the own one. -/
def others : List Nat := (List.range v.seats).filter fun i => i != v.me && v.alive.getD i false
/-- The chance in thousandths that each seat is a foe. -/
def fears : Array Nat := v.mind.chances v.seats (b.foe v.side) b.moves
/-- The same chance as an outside observer sees it. -/
def shade : Array Nat := v.crowd.chances v.seats b.liars b.moves
/-- The chance that each seat holds a strong role of an honest team. -/
def worth (crowd : Bool := false) : Array Nat := (if crowd then v.crowd else v.mind).chances v.seats b.strong b.moves
/-- Seats that the player knows as partners. -/
def pals : List Nat :=
  let g := b.pal v.own
  if g = 0 then [] else let l := v.mind.chances v.seats g; (List.range v.seats).filter fun i => i != v.me && 990 ≤ l.getD i 0
/-- The last role that a seat claimed. -/
def claimed (i : Nat) : Option Nat := v.said.foldl (init := none) fun r c => match c.fact with
  | .count [j] g 1 1 false => if c.by_ == i && j == i && g == 1 <<< g.log2 then some g.log2 else r
  | _ => r
def hasSaid (f : Fact) : Bool := v.said.any fun c => c.by_ == v.me && c.fact == f
end View

/-- The player makes a choice by chance now. -/
def slip (k : Skill) (dice : Dice) : Bool × Dice := dice.chance k.slips

/-- Up to `n` different entries by chance. -/
def some_ (l : List Nat) (n : Nat) (dice : Dice) : List Nat × Dice :=
  let (_,out,dice) := (List.range n).foldl (init := (l,([] : List Nat),dice)) fun (l,out,dice) _ =>
    let (k,dice) := dice.roll l.length
    match l[k]? with | some i => (l.eraseIdx k,out ++ [i],dice) | none => (l,out,dice)
  (out,dice)

/-- The usual choice for a night action. Liars strike the seat that looks strong and spare their partners. `Skill.mixes` tells how often
they strike by chance instead. Guards choose the seat that looks strong to all. Investigators choose the seat with the
greatest doubt. An action with `may` waits until the player is almost sure. -/
def prowl (b : Book) (a : Act) (v : View) (options : List Nat) (dice : Dice) : List Nat × Dice :=
  let (bad,dice) := slip v.mind.skill dice
  if bad || a.middle || a.want == .mix || a.picks != 1 then
    if bad && a.may then ([],dice) else some_ options a.picks dice
  else
    let fears := v.fears b
    let liar := !b.isHonest v.side
    let free := let p := v.pals b; let l := options.filter (!p.contains ·); if l.isEmpty then options else l
    let take (l : List Nat) (value : Nat → Nat) (least : Nat := 0) :=
      let (i,dice) := pickBest l value dice
      match i with | some i => if value i < least then ([],dice) else ([i],dice) | none => ([],dice)
    match a.want with
    | .harm | .hinder =>
      if liar then
        -- A guard expects a strike against the strongest seat, so a careful striker mixes its targets.
        let (mix,dice) := dice.chance (if v.mind.skill.hides then v.mind.skill.mixes else 0)
        if mix then some_ free 1 dice else
        let w := v.worth b; let s := v.shade b; take free fun i => 1+w.getD i 0*2+(1000-s.getD i 0)
      else take options (fun i => fears.getD i 0) (if a.may then 700 else 0)
    | .help =>
      let w := v.worth b true
      if liar then (match v.pals b with | [] => take (if options.contains v.me then [v.me] else options) fun _ => 1 | p => take (options.filter p.contains) fun _ => 1)
      else take options fun i => (1+w.getD i 0)*(1001-(if i == v.me then 0 else fears.getD i 0))
    | _ => take options fun i => let f := fears.getD i 0; if f < 500 then f else 1000-f

/-! ## One night -/

/-- What an action did: the seat, the action, its targets and if a block stopped it. -/
abbrev Deed := Nat × String × List Nat × Bool

/-- The places that an action can choose. -/
def Act.options (a : Act) (n : Night) (seats me : Nat) (used : List (Nat × String × Nat × List Nat)) : List Nat :=
  if a.middle then (List.range (n.cards.size-seats)).map (seats+·) else
  let last := if a.again then [] else (used.filter fun (i,name,day,_) => i == me && name == a.name && day+1 == n.day).flatMap (·.2.2.2)
  (List.range seats).filter fun i => n.alive.getD i false && (a.self || i != me) && !last.contains i

/-- Play all actions in their order. The card at the start of the night gives the actions of a seat. -/
def resolve (b : Book) (seats : Nat) (used : List (Nat × String × Nat × List Nat)) (n : Night) (choose : Nat → Act → List Nat → Dice → List Nat × Dice) (dice : Dice) : Night × List Deed × Dice := Id.run do
  let first := n.cards
  let mut n := n
  let mut dice := dice
  let mut deeds : List Deed := []
  let mut joint : List String := []
  for (role,a,groups) in b.acts do
    if n.day < a.from_ then continue
    for i in [0:seats] do
      if first.getD i 0 != role || !n.alive.getD i false then continue
      if a.joint && joint.contains a.name then continue
      if a.uses.any fun k => k ≤ used.countP fun (j,name,_,_) => j == i && name == a.name then continue
      if n.blocked.getD i false then
        deeds := (i,a.name,[],true) :: deeds
        continue
      let (l,d) := choose i a (a.options n seats i used) dice
      dice := d
      if a.joint then joint := a.name :: joint
      if l.isEmpty then continue
      n := a.effect groups n i l
      deeds := (i,a.name,l,false) :: deeds
  return (n,deeds.reverse,dice)

/-- Imagine the night in each possible world. `me` keeps the own choices and the own results. All other seats choose by chance. -/
def imagine (b : Book) (seats : Nat) (used : List (Nat × String × Nat × List Nat)) (n : Night) (me : Option Nat) (deeds : List Deed) (results : List Fact) (m : Memory) (dice : Dice) : Memory × Dice := Id.run do
  let mut worlds := #[]
  let mut weights := #[]
  let mut dice := dice
  for i in [0:m.worlds.size] do
    let w := m.worlds.getD i default
    let k := m.weights.getD i 0
    if k = 0 then continue
    let choose (i : Nat) (a : Act) (options : List Nat) (d : Dice) : List Nat × Dice :=
      if some i == me then ((deeds.filter fun (j,name,_,_) => j == i && name == a.name).flatMap (·.2.2.1),d) else some_ options a.picks d
    let (n',_,d) := resolve b seats used {n with cards := w.now, thinks := w.thinks, moves := []} choose dice
    dice := d
    let same := me.all fun me => (n'.notes.toList.filter (·.1 == me)).map (·.2) == results
    if same then
      worlds := worlds.push {w with now := n'.cards, thinks := n'.thinks, moves := n'.moves ++ w.moves}
      weights := weights.push k
  if worlds.isEmpty then return ({m with lost := m.lost+1},dice)
  let bits := (1000*Float.log2 ((m.weights.foldl (· + ·) 0).real/(weights.foldl (· + ·) 0).real)).toUInt64.toNat
  return ({m with worlds, weights, notes := m.notes ++ (results.map fun fact => {fact}).toArray, learned := m.learned+bits},dice)

/-- A seat falls if a strike hits it and nobody protects it. -/
def struck (n : Night) (i : Nat) : Bool := n.saves.getD i 0 == 0 && 0 < n.hits.getD i 0

/-- All players see something that a role of this group causes less often: with `rate` thousandths of the chance of all other roles. -/
def State.unlikely (s : State) (i : Nat) (g : Group) (rate : Nat) : State := s.public_ (soft := true) fun w => if g.testBit (w.card i) then rate else 1000

/-- The rules of a night. `falls` tells who leaves after all actions. -/
structure NightRule where
  reveal : Reveal := .role
  falls : Night → Nat → Bool := struck
  seconds : Nat := 60
  ghosts : Bool := false
  choose : Book → Act → View → List Nat → Dice → List Nat × Dice := prowl
  /-- A last rule of the design after the night. -/
  after : Book → Night → State → State := fun _ _ s => s

/-- Play the night of a table. -/
def NightRule.play (r : NightRule) (b : Book) (s : State) : State := Id.run do
  let night : Night := {day := s.day, alive := s.alive, cards := s.cards, thinks := s.thinks, marks := s.marks, hits := Array.replicate s.seats 0, saves := Array.replicate s.seats 0, blocked := Array.replicate s.seats false}
  let (n,deeds,dice) := resolve b s.seats s.used night (fun i a l d => r.choose b a (s.view i) l d) s.dice
  let mut s := {s with dice, cards := n.cards, thinks := n.thinks, marks := n.marks, moves := n.moves ++ s.moves}
  if b.moves then
    let results (i : Nat) := (n.notes.toList.filter (·.1 == i)).map (·.2)
    for i in [0:s.seats] do
      if s.here i then
        let (m,dice) := imagine b s.seats s.used night (some i) deeds (results i) (s.minds.getD i {}) s.dice
        s := {s with dice, minds := s.minds.setIfInBounds i m}
    let (crowd,dice) := imagine b s.seats s.used night none [] [] s.crowd s.dice
    s := {s with dice, crowd}
  else
    for (i,fact) in n.notes do s := s.tell i {fact}
  s := {s with used := deeds.filterMap (fun (i,name,l,stop) => if stop then none else some (i,name,s.day,l)) ++ s.used}
  for (i,name,l,stop) in deeds do s := s.note (.acted i name l stop)
  for i in [0:s.seats] do
    if s.here i && r.falls n i then s := (s.leave i .night).expose b i r.reveal true
  return r.after b n s

def NightRule.phase (r : NightRule) (name : String := "night") : Phase := {name, run := r.play, seconds := fun _ => r.seconds, ghosts := r.ghosts}

end Gamelib.Masquerade
