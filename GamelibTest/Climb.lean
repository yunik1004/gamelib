import Gamelib.Space.Climb

/-! Broken maps, bounds over all routes, real choices and maps from rules. -/
namespace GamelibTest.Climb
open Gamelib Gamelib.Climb

/-- Two starts, a fork on the left and a common top. -/
def small : Climb Char := ⟨[#[⟨'f',[0,1]⟩,⟨'f',[1]⟩],#[⟨'e',[0]⟩,⟨'r',[0]⟩],#[⟨'b',[]⟩]]⟩
#guard small.issues == []
#guard small.routes == [['f','e','b'],['f','r','b'],['f','r','b']]
#guard small.count == 3
#guard small.often (· == 'e') == some (0,1)
#guard small.often (· == 'f') == some (1,1)
#guard small.span (fun c => if c == 'e' then -5 else 2) == some (-1,6)
#guard small.follow (fun c => if c == 'e' then 1 else 0) == ['f','e','b']
#guard small.follow (fun c => if c == 'e' then -1 else 0) == ['f','r','b']

/-! Faults -/
def none_ : Climb Char := ⟨[]⟩
#guard none_.issues == [.empty] && none_.routes == [] && none_.span (fun _ => 1) == none && none_.count == 0
#guard (Climb.mk [#[⟨'f',[0]⟩],(#[] : Array (Node Char))]).issues == [.bare 1,.missing 0 0 0]
#guard (Climb.mk [#[⟨'f',[]⟩],#[⟨'b',[]⟩]]).issues == [.deadEnd 0 0,.lonely 1 0]
#guard (Climb.mk [#[⟨'f',[1]⟩,⟨'f',[0]⟩],#[⟨'a',[]⟩,⟨'b',[]⟩]]).issues == [.crossed 0 0 1]
#guard (Climb.mk [#[⟨'f',[0,0]⟩],#[⟨'b',[]⟩]]).issues == [.repeated 0 0]
#guard (Climb.mk [#[⟨'f',[0]⟩],#[⟨'b',[3]⟩]]).issues == [.missing 1 0 3]
-- Two links to one place do not cross.
#guard (Climb.mk [#[⟨'f',[0,1]⟩,⟨'f',[1]⟩],#[⟨'a',[]⟩,⟨'b',[]⟩]]).issues == []
-- A route into a dead end does not count for the bounds.
def dead : Climb Char := ⟨[#[⟨'f',[0,1]⟩],#[⟨'e',[]⟩,⟨'r',[0]⟩],#[⟨'b',[]⟩]]⟩
#guard dead.issues == [.deadEnd 1 0] && dead.often (· == 'e') == some (0,0) && dead.count == 1

/-! Choices. Two equal rooms are no real choice. -/
#guard small.choices == some (0,1)
def same : Climb Char := ⟨[#[⟨'f',[0,1]⟩],#[⟨'r',[0]⟩,⟨'r',[0]⟩],#[⟨'b',[]⟩]]⟩
#guard same.choices == some (0,0)
-- `lead` takes the first place of a tie and nothing without a place.
#guard lead (fun _ => 0) same.floors [0] == some 0 && lead (fun _ => 0) (same.floors.drop 1) [0,1] == some 0 && lead (fun _ => 0) same.floors [] == none

/-! Bounds hold for each route, also for the many routes of a large map. -/
example (route : List Char) (h : route ∈ small.routes) : (route.map fun c => if c == 'e' then (1 : Int) else 0).sum ≤ 1 := by
  obtain ⟨s,eq,_,high⟩ := span_bounds (weight := fun c => if c == 'e' then 1 else 0) h
  have : small.span (fun c => if c == 'e' then 1 else 0) = some (0,1) := by decide
  rw [this] at eq
  cases eq
  exact high

/-! Maps from rules -/
def spec : Spec Char := {floors := 10,width := 5,paths := 5,top := 'b',base := 'f',rooms := [('f',5),('e',2),('r',2)],fixed := [(0,'f'),(8,'r')],after := [('e',3)],apart := ['e','r']}
def maps : List (Climb Char) := (List.range 60).map fun k => (spec.draw (.ofSeed k)).1
#guard maps.all fun m => m.issues == [] && m.floors.length == 10
#guard maps.all fun m => (m.floors.take 3).all (·.all (·.room != 'e'))
#guard maps.all fun m => (m.floors[8]?).any (·.all (·.room == 'r')) && (m.floors[9]?) == some #[⟨'b',[]⟩]
def twice (c : Char) : List Char → Bool | a :: b :: l => (a == c && b == c) || twice c (b :: l) | _ => false
#guard maps.all fun m => m.floors.length == 10 && (m.routes.take 200).all fun r => !twice 'e' r && !twice 'r' r
-- The table and the list of routes agree.
#guard (maps.take 10).all fun m => m.count == m.routes.length &&
  m.often (· == 'e') == some ((((m.routes.map (·.count 'e')).min?.getD 0 : Nat) : Int),(((m.routes.map (·.count 'e')).max?.getD 0 : Nat) : Int))
#guard (spec.draw (.ofSeed 4)).1 == (spec.draw (.ofSeed 4)).1 && (spec.draw (.ofSeed 4)).1 != (spec.draw (.ofSeed 5)).1
-- One column and one path make a line. Without a fitting room each place gets the base room.
#guard ({spec with width := 1,paths := 1,rooms := [],fixed := []}.draw (.ofSeed 0)).1.routes == [['f','f','f','f','f','f','f','f','f','b']]
-- A limit that no map meets gives no map.
#guard (spec.drawWith (fun m => (m.often (· == 'e')).any (2 ≤ ·.2)) 50 (.ofSeed 1)).1.any fun m => (m.often (· == 'e')).any (2 ≤ ·.2)
#guard (spec.drawWith (fun _ => false) 5 (.ofSeed 1)).1 == none
end GamelibTest.Climb
