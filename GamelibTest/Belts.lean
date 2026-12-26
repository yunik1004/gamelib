import Gamelib.Simulation.Belts

namespace GamelibTest.Belts
open Gamelib Gamelib.Belts Gamelib.Placement

/-! ## A plate works on a grid -/

-- Items: 0 ore, 1 plate, 2 slag.
def book : RecipeBook := #[{name := "dig",gives := [(0,1)],ticks := 20},{name := "smelt",takes := [(0,1)],gives := [(1,1)],ticks := 40,power := 100},
  {name := "roast",takes := [(0,1)],gives := [(1,1),(2,1)],ticks := 40}]
def digger : Part := .block "digger" (.machine 0) 1 1 [((0,0),0,none)]
def smelter (r : Nat := 1) : Part := .block "smelter" (.machine r) 1 1 [((0,0),0,none)]
def hub (wants : Option (List Nat) := none) : Part := .block "hub" (.hub wants) 1 1
def row (r : Nat) (wants : Option (List Nat) := none) : List (Piece Part) := [⟨digger,(0,0),0⟩] ++ drag [(1,0),(3,0)] 0 ++ [⟨smelter r,(4,0),0⟩] ++ drag [(5,0),(6,0)] 0 ++ [⟨hub wants,(7,0),0⟩]
def works : Belts := ofLayout book 3 (row 1) (some 100)
#guard (rules (box 8 1).contains).issues (row 1) == [] && nodeOf (row 1) 4 == 4
-- The smelter needs 40 ticks and the digger 20. So the smelter sets the rate, and the digger waits behind a full belt for half of the time.
#guard works.rate? 1 == some (1/40) && works.bottlenecks 1 == [1] && works.stuck? == some false
-- Belts that need 80 ticks for a cell hold the line back. The machines are no bottleneck then.
#guard (works.withPace 80).rate? 1 == some (1/80) && (works.withPace 80).bottlenecks 1 == [] && (works.withPace 2).rate? 1 == works.rate? 1
#guard works.halts (works.run works.begin_ 990).1 == [(0,.full 0),(4,.runs)]
-- With half of the power, the smelter has half of its speed. Without power, the line stops.
#guard ({works with mains := some 50} : Belts).rate? 1 == some (1/80) && ({works with mains := some 0} : Belts).stuck? == some true
-- Slag that the hub does not want blocks the line for ever: a deadlock. A hub for everything lets it run.
#guard (ofLayout book 3 (row 2 (some [1]))).stuck? == some true && (ofLayout book 3 (row 2)).rate? 2 == some (1/40)
#guard works.round? works.begin_ 5 |>.isNone

/-! ## Lay the belts by search -/

def yard : Placement.Rules Part Slot := rules (box 12 8).contains
def loose : List (Piece Part) := [⟨digger,(0,0),0⟩,⟨smelter,(5,5),2⟩,⟨hub,(11,0),0⟩]
def wired : Option (List (Piece Part)) := wire? yard (.belt 5) [(0,none,1),(1,none,2)] loose
#guard wired.any fun l => (ofLayout book 3 l).rate? 1 == some (1/40)
#guard (wire? yard (.belt 5) [(0,none,1)] loose).isNone && (wire? (rules (box 4 8).contains) (.belt 5) [(0,none,1),(1,none,2)] loose).isNone
-- The search also places the smelter and the hub, here on a few spots that are apart.
def planned : Option (List (Piece Part)) := design? yard (.belt 5) [smelter,hub] [(0,none,1),(1,none,2)] [(4,3),(8,6),(0,4)] [⟨digger,(0,0),0⟩]
#guard planned.any fun l => (ofLayout book 3 l).rate? 1 == some (1/40) && 3 < l.length
#guard (design? yard (.belt 5) [smelter,hub] [(0,none,1),(1,none,2)] [(4,3)] [⟨digger,(0,0),0⟩]).isNone

/-! ## Parts between belts -/

def feed (n : Nat) : List (Nat × Nat × Nat) := [(0,0,n)]
def twoWays (second : Work) : Belts := line #[{name := "give",takes := [(0,1)],gives := [(1,1)]}] 3 #[{work := .machine 0,ways := [⟨1,none⟩]},{work := .belt 2,ways := [⟨2,none⟩,⟨3,none⟩]},{work := .hub},{work := second}]
def split (second : Work) (n : Nat) : List Nat := let x := ((twoWays second).run ((twoWays second).begin_ (feed n)) 400).2; [x.home.getD (2*3+1) 0,x.home.getD (3*3+1) 0]
-- A splitter shares evenly, and a shut side gets nothing.
#guard split .hub 20 == [10,10] && split (.hub (some [2])) 20 == [20,0]
-- A crossing keeps its lanes apart.
def cross : List (Piece Part) := [⟨digger,(0,1),0⟩,⟨.bridge 5,(1,1),0⟩,⟨hub (some [0]),(2,1),0⟩,⟨{digger with lanes := [.machine 1]},(1,0),1⟩,⟨hub (some [1]),(1,2),0⟩]
#guard (rules (box 3 3).contains).issues cross == []
#guard let b := ofLayout book 3 cross; let x := (b.run (b.begin_ [(4,0,2)]) 300).2; x.home.getD (3*3+0) 0 ≥ 10 && x.home.getD (5*3+1) 0 == 2

/-! ## A mail room without a grid: a sorter, a store and a lamp that burns oil -/

-- Items: 0 bag, 1 letter, 2 parcel, 3 oil.
def mail : Belts := line #[{name := "truck",gives := [(0,1)],ticks := 30},{name := "open a bag",takes := [(0,1)],gives := [(1,4),(2,1)],ticks := 10,power := 5},{name := "oil",gives := [(3,1)],ticks := 50}] 4
  #[{work := .machine 0,ways := [⟨1,none⟩]},{work := .machine 1,ways := [⟨2,none⟩]},{work := .belt 2,ways := [⟨3,some 2⟩,⟨4,none⟩]},{work := .hub (some [2])},{work := .store 6,ways := [⟨5,none⟩]},{work := .hub (some [1])},
    {work := .machine 2,ways := [⟨7,none⟩]},{work := .burner 3 60 5}]
#guard mail.rate? 1 == some (2/15) && mail.rate? 2 == some (1/30) && mail.rate? 0 == some 0
-- Over 500 ticks, each item is in the room, used or delivered.
#guard let (s,x) := mail.run mail.begin_ 500; (List.range 4).all fun k => s.sum k+x.used.getD k 0 == x.made.getD k 0
example (s : Now mail) : (mail.step s).1.sum 2 + (mail.step s).2.used.getD 2 0 = s.sum 2 + (mail.step s).2.made.getD 2 0 := mail.step_balance s 0 2 (by decide)
end GamelibTest.Belts
