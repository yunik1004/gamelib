import Gamelib.Simulation.BlockWorld.Pilot

/-! Whole games of computer players in worlds of blocks, and what they show: how often and when a player wins, what hurt, what the player dug and made, and whether the books agree.

`World.faults` compares each state with the first one. Goods and blocks must not appear or disappear without an entry in the book, and the light must be that of a new calculation. -/

namespace Gamelib.BlockWorld

/-- How many blocks of each kind a grid has. -/
def Grid.tally (g : Grid) (kinds : Nat) : Array Nat := Id.run do
  let mut l := Array.replicate kinds 0
  for k in g.cells do l := add l k 1
  return l

/-- Rules that this state breaks. `start` holds the goods of the bag and the blocks of the world at the start. The list is empty for each state that play can reach, or the engine has a fault. -/
def World.faults (g : Game) (start : Array Nat × Array Nat) (w : World) : List String := Id.run do
  let b := w.book
  let mut l := []
  for i in [0:g.items.size] do
    if get start.1 i+get b.dug i+get b.made i ≠ get w.bag i+get b.spent i+get b.eaten i+get b.placed i+get b.worn i+get b.lost i then l := s!"the book of {(g.item i).name}" :: l
  let now := w.grid.tally g.blocks.size
  for k in [0:g.blocks.size] do
    if get start.2 k+get b.came k ≠ get now k+get b.went k then l := s!"the number of {(g.block k).name}" :: l
  let fresh := w.grid.lit g.optics
  if w.grid.sky != fresh.sky then l := "the light of the sky" :: l
  if w.grid.lamp != fresh.lamp then l := "the light of the lamps" :: l
  if g.rules.slots < World.slotsUsed g w.bag then l := "the slots of the bag" :: l
  if w.grid.onRim w.at_ then l := "the body in the rim" :: l
  if g.rules.health < w.health || g.rules.food < w.food then l := "health or food over the limit" :: l
  return l

/-- What one game showed. `ticks` is its length. `first` gives for each good the tick at which the player had it for the first time. -/
structure Report where
  won : Bool
  ticks : Nat
  left : Nat
  height : Nat
  book : Book
  bag : Array Nat
  faults : List String := []
  deriving Repr, Inhabited

/-- Play one game. With `audit`, `World.faults` reads the state after each `pace` ticks, usually a day, and at the end of the game.
`rule` can change the state after each tick, for a rule that the engine does not have. -/
def Game.play (g : Game) (skill : Skill) (goals : List Goal) (seed : Nat) (audit : Bool := false) (rule : World → World := id) (pace : Nat := g.rules.day) : Report := Id.run do
  let mut w := g.begin_ seed
  let start := (w.bag,if audit then w.grid.tally g.blocks.size else #[])
  let mut m : Mind := {goals, dice := .ofSeed (seed+7777777), natural := g.natural, prices := (Array.range g.items.size).map g.price}
  let mut faults := []
  for _ in [0:g.design.limit+1] do
    if w.over.isSome then break
    let mut order := .wait
    if w.busy = 0 && w.holds g w.at_ then
      let (o,m') := m.think g skill w
      order := o
      m := m'
    w := rule (w.tick g order)
    if audit && w.time % pace = 0 then faults := faults ++ w.faults g start
  if audit then faults := faults ++ w.faults g start
  return {won := w.over == some true, ticks := w.time, left := w.health, height := w.at_/w.grid.up, book := w.book, bag := w.bag, faults := faults.eraseDups}

/-- Play a list of seeds, each one in its own world. -/
def Game.games (g : Game) (skill : Skill) (goals : List Goal) (seeds : List Nat) (audit : Bool := false) : List Report :=
  let l := seeds.toArray
  Lab.sweepWith l.size (fun _ => anew g) fun g k => g.play skill goals (get l k) audit

namespace Report
variable (g : Game) (r : Report)
def deaths : Nat := r.book.deaths.size
/-- The tick at which the player had a good for the first time. -/
def first? (item : String) : Option Nat := r.book.first.getD (g.itemOf item) none
/-- How many blocks of a kind the player dug, and how often a recipe ran. -/
def dug (kind : String) : Nat := get r.book.broke (g.kindOf kind)
def made (recipe : String) : Nat := get r.book.crafts ((g.crafts.findIdx? (·.name == recipe)).getD g.crafts.size)
/-- The names of the causes of lost health in the order of `Book.harm`. -/
def causes : Array String := g.creatures.map (·.name) ++ g.names ++ #["fall","crush","hunger"]
/-- Lost health by its cause, without the zeros. -/
def harms : List (String × Nat) := ((causes g).toList.zip r.book.harm.toList).filter (0 < ·.2)
/-- The causes of all defeats. -/
def fates : List String := r.book.deaths.toList.map fun (_,c,_) => (causes g).getD c ""
end Report

/-- The percent of won games. -/
def rate (l : List Report) : Rat := 100*Lab.share l (·.won)
/-- The mean time of the won games in ticks. -/
def usualTime (l : List Report) : Rat := Lab.mean ((l.filter (·.won)).map fun r => (r.ticks : Rat))

end Gamelib.BlockWorld
