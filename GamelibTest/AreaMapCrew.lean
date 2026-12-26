import Gamelib.Space.AreaMap.Crew

/-! Exact maps for several players: guards, moves together, facts, dead ends and mistakes in a map. -/
namespace GamelibTest.AreaMapCrew
open Gamelib AreaMap

inductive Room where | hall | plate | vault deriving Repr, BEq, DecidableEq, Hashable
abbrev Map := AreaMap.Crew Room String
abbrev Party := AreaMap.Crew.Party Room String

/-- A door opens while somebody stands on the plate. The vault has a lever that keeps it open. -/
def door (lever : Bool := true) : Map := {
  places := [.hall,.plate,.vault]
  ways := [{src := .hall, dst := .plate},{src := .plate, dst := .hall},{src := .hall, dst := .vault, helps := [{place := .plate}]}] ++
    if lever then [{src := .vault, dst := .vault, sets := ["lever"]},{src := .hall, dst := .vault, needs := ["lever"]}] else []}
def two : List (Nat × Room) := [(0,.hall),(1,.hall)]
def home (p : Party) : Bool := p.at_.all (·.2 == .vault)

#guard door.issues two == []
#guard door.walkthrough two home 9 == .found [⟨0,[0]⟩,⟨2,[1]⟩,⟨1,[0]⟩,⟨3,[1]⟩,⟨4,[0]⟩]
-- A player cannot hold the door for the own way.
#guard door.walkthrough [(0,.hall)] home 9 == .unreachable
#guard (door false).walkthrough two home 9 == .unreachable
#guard door.walkthrough two home 3 == .cutoff
#guard door.softlock two home 20 matches .safe _
/-- Nobody comes back out of a pit. -/
def pit : Map := {door with ways := door.ways.filter (·.src != .plate)}
#guard pit.walkthrough two home 9 == .unreachable
#guard pit.walkthrough [(0,.hall),(1,.plate)] (fun p => p.at_.contains (0,.vault)) 9 == .found [⟨1,[0]⟩]
#guard (pit.softlock two (fun p => p.at_.any (·.2 == .vault)) 20) matches .trapped _

/-- The answer of the search covers all sequences of moves. The second check above evaluates the condition. -/
theorem one_never (search : door.walkthrough [(0,.hall)] home 9 = .unreachable) {s : Party} (h : (door.system [(0,.hall)]).Reachable s) : home s = false :=
  door.walkthrough_unreachable search h
/-- Each step of the system is a move of the list, and keeps the number of the players. -/
theorem two_stay {s t : Party} {a : AreaMap.Crew.Move} (h : door.step [0,1] s a = some t) : a ∈ door.moves [0,1] ∧ t.at_.length = s.at_.length :=
  ⟨door.step_mem_moves h,door.step_length h⟩

/-! ## Several players at once, chosen players and players who never move -/

def crate (together : Nat) (who : List Nat := []) : Map := {places := [.hall,.vault], ways := [{src := .hall, dst := .vault, together, who}]}
#guard (crate 2).walkthrough two home 9 == .found [⟨0,[0,1]⟩]
#guard (crate 2).walkthrough [(0,.hall)] home 9 == .unreachable
#guard (crate 1 [1]).walkthrough two home 9 == .unreachable
#guard (crate 1 [1]).walkthrough two (fun p => p.at_.contains (1,.vault)) 9 == .found [⟨0,[1]⟩]
#guard {crate 1 with still := [0]}.walkthrough two home 9 == .unreachable
-- A still player can hold the door.
#guard {door with still := [0]}.walkthrough [(0,.plate),(1,.hall)] (fun p => p.at_.contains (1,.vault)) 9 == .found [⟨2,[1]⟩]
-- Two guards need two other players, and a guard can ask for one of them.
def heavy (who : List Nat) : Map := {places := [.hall,.plate,.vault], ways := [{src := .hall, dst := .vault, helps := [{place := .plate, count := 2, who}]}]}
#guard (heavy []).walkthrough [(0,.hall),(1,.plate),(2,.plate)] (fun p => p.at_.contains (0,.vault)) 9 == .found [⟨0,[0]⟩]
#guard (heavy []).walkthrough [(0,.hall),(1,.plate)] (fun p => p.at_.contains (0,.vault)) 9 == .unreachable
#guard (heavy [1]).walkthrough [(0,.hall),(1,.plate),(2,.plate)] (fun p => p.at_.contains (0,.vault)) 9 == .unreachable
#guard AreaMap.Crew.picks 2 [0,1,2] == [[0,1],[0,2],[1,2]] && AreaMap.Crew.picks 0 [0] == [[]] && AreaMap.Crew.picks 2 [0] == []
-- `without` closes a way after a fact.
#guard {door with ways := [{src := .hall, dst := .vault, without := ["alarm"]},{src := .vault, dst := .hall, sets := ["alarm"]}]}.walkthrough two home 9
  (held := ["alarm"]) == .unreachable

/-! ## States and equal players -/

#guard (door.states two 0) == ([⟨two,[]⟩],false)
#guard (door.states two 20).2 && (door.states two 20).1.length == 13
-- Two equal players leave fewer states, and each of them stands for all changes of the players.
#guard ((door.states two 20 [] [[0,1]]).1.length == 8)
#guard (door.states two 20).1.all fun p => (door.states two 20 [] [[0,1]]).1.contains (door.sorted [[0,1]] p)
#guard door.sorted [[0,1]] ⟨[(0,.vault),(1,.hall)],[]⟩ == ⟨[(0,.hall),(1,.vault)],[]⟩ && door.sorted [] ⟨[(0,.vault),(1,.hall)],[]⟩ == ⟨[(0,.vault),(1,.hall)],[]⟩

/-! ## Mistakes in a map -/

#guard {door with places := [Room.hall,.hall,.plate]}.issues two == [.repeated .hall,.unknown .vault]
#guard {door with ways := [{src := .hall, dst := .plate, needs := ["key"], without := ["alarm"]}]}.issues two == [.ungranted "key",.ungranted "alarm"]
#guard {door with ways := [{src := .hall, dst := .plate, needs := ["key"]}]}.issues two ["key"] == []
#guard (crate 0).issues two == [.badCount 0] && (crate 3).issues two == [.badCount 0] && (crate 2 [1]).issues two == [.badCount 0]
end GamelibTest.AreaMapCrew
