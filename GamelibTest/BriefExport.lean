import Gamelib.Tactic.Brief.Export

/-! Turn a small brief into text, and split it. -/

namespace GamelibTest.BriefExport
open Gamelib.DesignDoc Gamelib.DesignDoc.Brief.Export
open Lean

/-- Steps of a walk. -/
def pace : Nat := 4
/-- A hall with a length. -/
structure Hall where
  length : Nat
  deriving Repr
def hall : Hall := ⟨3*pace⟩
def words : List (String × String) := [("door","The door is warm.")]
/-- A calculated table. -/
def steps : List (Nat × Nat) := (List.range 4).map fun i => (i,i*pace)
def trial : List Nat := List.range 300
def trials : Gamelib.Lab.StoredTrials Nat := {
  rows := [{name := "slow",setup := 1,games := 200,won := 90,head := 0},{name := "fast",setup := 2,games := 200,won := 30,head := 0}],mark := ""}
def sums : Gamelib.Lab.StoredMeans Nat := {rows := [{name := "steps",setup := 1,games := 4,sum := 10,squares := 30,head := 0}],mark := ""}
private def unlinked : Nat := 7
/-- A thing without `Repr`. -/
structure Lamp where
  watts : Nat
  glow : Nat → Nat
def lamps : List Lamp := (List.range 5).map fun i => ⟨i*pace,id⟩
def lamp : Lamp := ⟨10*pace,id⟩
/-- Lit rooms of all rooms. -/
def share (n : Nat) : Nat × Nat := (n*pace,40)
def lit (n : Nat) : Bool := let s := share n; s.2 ≤ 2*s.1
inductive Far where | near | far deriving BEq
def near (l : List Nat) : Far := if l.length*pace < 20 then .near else .far
def walks : List (String × List Nat × (Nat → Nat)) := [("hall",[1,2],id),("yard",[3],id)]
def deep : Nat → Bool | 0 => true | n+1 => deep n

def brief : List (Brief Nat) := [
  ⟨1,"The hall",[``hall,``Nat.gcd],[.sample "The hall is long" (hall.length == 12),.sample "The hall is short" (hall.length == 3),.review "Walk through it.",.option "A second door"]⟩,
  ⟨2,"The words",[``words,``hall,``steps,``trial,``lamps,``lamp],[.sample "Each thing has a line" (!words.isEmpty)]⟩,
  ⟨3,"The light",[``lit],[.sample "Half of the rooms have light" (lit 5),
    .sample "The walk grows" (steps.all fun (i,n) => i ≤ n),.sample "It ends" (deep 3),
    .sample "Each walk is short" (walks.all fun (_,w) => near w.1 == .near),
    .sample "Slow wins more" (trials.holds ["slow","fast"] fun l => l.length == 2),
    .sample "Few steps" (sums.holds ["steps"] fun l => l.length == 1),.sample "Twice" (1 < hall.length),
    .sample "Twice" (2 < hall.length)]⟩]
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Feels small in a large hall.",[.limit "The hall is long" (.assumed "Ten meters look long.")],["The hall has no sound."]⟩,
  ⟨2,"Wonders who was here before.",[],[]⟩,⟨3,"Sees the way.",[],[]⟩]

private def told (pick : String := "") := Brief.Export.read `GamelibTest.BriefExport "." pick

-- The text needs no exporter of the design. Linked definitions come from the source, and those behind them too.
run_meta
  let x ← told
  let a := x.rows[0]!
  unless x.rows.length == 3 && a.aim == "Feels small in a large hall." && a.gaps == ["The hall has no sound."] && a.reviews == ["Walk through it."] && a.open_ == ["Open choice: A second \
    door"] do throwError "{repr a}"
  unless a.samples == [⟨"The hall is long",true,"assumed: Ten meters look long.",["hall.length = 12"]⟩,⟨"The hall is short",false,"",["hall.length = 12"]⟩] do throwError "{repr a.samples}"
  let item (n : String) := ((x.items.find? (·.name.endsWith n)).map (·.text)).getD ""
  unless item "pace" == "/-- Steps of a walk. -/\ndef pace : Nat := 4" && (item ".hall").contains "3*pace" && (item "Hall").contains "length : Nat" do throwError "{repr x.items}"
  unless (item "words").contains "The door is warm." && (item "gcd").contains "From the library" do throwError "{repr x.items}"
  -- A calculated list shows its entries, and a long one only its size and its start. A written list stays as it is.
  unless (item "steps").endsWith "Value of `steps`: 4 entries: [(0, 0), (1, 4), (2, 8), (3, 12)]" && (item "trial").endsWith "300 entries, and the first three are [0, 1, 2]" do throwError item "trial"
  unless !(item "words").contains "Value of" && (item ".hall").contains "{ length := 12 }" do throwError item ".hall"
  -- A sample shows the numbers inside of the check that it calls. A recursive check and two samples with the same label show none.
  let numbers := x.rows[2]!.samples.map (·.numbers)
  unless numbers == [["(share 5).snd = 40","2 * (share 5).fst = 40"],["steps = 4 entries: [(0, 0), (1, 4), (2, 8), (3, 12)]"],[],
      ["x.snd.fst.length * pace for each x of walks = 2 entries: [8, 4]"],
      ["stored trials = 2 entries: [\"slow: 45.0 of 100 in 200 games\", \"fast: 15.0 of 100 in 200 games\"]"],
      ["stored trials = 1 entries: [\"steps: mean 2.50 in 4 games\"]"],[],[]] do throwError "{repr numbers}"
  unless x.parts.any (·.text.contains "- Half of the rooms have light\n  Measured: (share 5).snd = 40; 2 * (share 5).fst = 40\n") && !x.overview.contains "Measured" do throwError "No numbers"
  -- Without `Repr`, a structure shows its readable fields, and a list its length too.
  unless (item "lamp").endsWith "Value of `lamp`: watts := 40" do throwError item "lamp"
  unless (item "lamps").endsWith "5 entries, and the first three are [watts := 0, watts := 4, watts := 8]" do throwError item "lamps"
  -- No row leads to this definition, so a reader never sees it.
  unless item "unlinked" == "" do throwError "An unlinked definition is in the text"
  unless x.intro == "Turn a small brief into text, and split it." do throwError x.intro
  -- The text survives a file, and another text has another mark.
  let .ok y := (fromJson? (toJson x) : Except String Brief.Export) | throwError "The text does not come back"
  unless y == x && y.mark == x.mark && {x with intro := "Other"}.mark != x.mark do throwError "Wrong mark"
  -- One part holds all rows. Small parts hold each row, and no part ends without a name for its row.
  let one := x.parts
  let l := x.parts 300
  unless one.map (·.rows) == [["1","2","3"]] && 1 < l.length && (l.flatMap (·.rows)).eraseDups == ["1","2","3"] do throwError "{repr l}"
  unless l.all fun p => p.text.contains "# Row " do throwError "A part has no row"
  unless l.any (·.text.contains "The door is warm.") do throwError "A part lost a definition"
  -- A small allowance names what it leaves out.
  unless (x.parts 60000 10).any (·.text.contains "Not shown here: ") do throwError "A definition disappeared without a word"
  unless x.overview.contains "Calculated and FALSE:\n- The hall is short" && x.overview.contains "Definitions: words, hall, steps, trial, lamps, lamp" do throwError x.overview

-- A name that fits no brief gives an error and not an empty text.
run_meta
  let failed ← try discard <| told "Cellar"; pure false catch _ => pure true
  unless failed do throwError "A missing brief passed"

#guard (pieces 10 "aaaa\nbbbb\ncccc").map (·.trimAscii.toString) == ["aaaa\nbbbb","cccc"]
#guard value 4 "abcdef" == "\"abc … (8 letters)"
#guard pieces 20 "short" == ["short"]

namespace Silent
open scoped Gamelib.DesignDoc.Brief.Export.Quiet
-- In a copy for the exporter, a failing guard does not stop the text.
#guard false
run_cmd throwError "never"
end Silent

end GamelibTest.BriefExport
