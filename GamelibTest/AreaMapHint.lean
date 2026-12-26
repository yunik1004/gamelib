import Gamelib.Space.AreaMap.Hint

/-! Follow the hints on small and on random maps, and compare them with the search. -/
namespace GamelibTest.AreaMapHint
open Gamelib AreaMap

/-- Room 1 needs the key of room 0. The stone is of no use. Morning burns the note. -/
def house : AreaMap Nat String where
  places := [0,1,2]
  doors := both 0 1 ["key"] ++ both 0 2
  finds := [⟨0,"stone",[],[]⟩,⟨2,"key",[],[]⟩,⟨1,"note",[],["morning"]⟩,⟨0,"morning",[],[]⟩,⟨0,"proof",["note","morning"],[]⟩]
def proof : Goal Nat String := {facts := [["proof"]]}

-- The hint names the key and not the stone.
#guard house.hint? ⟨0,[]⟩ proof == some ⟨[.go 2,.take "key"],2,some "key"⟩
#guard house.hint? ⟨0,["key"]⟩ proof == some ⟨[.go 1,.take "note"],1,some "note"⟩
#guard house.hint? ⟨1,["key","note"]⟩ proof == some ⟨[.go 0,.take "morning"],0,some "morning"⟩
#guard house.hint? ⟨0,["key","note","morning"]⟩ proof == some ⟨[.take "proof"],0,some "proof"⟩
-- The goal is reached, or the note is lost.
#guard house.hint? ⟨0,["proof"]⟩ proof == none
#guard house.hint? ⟨0,["morning"]⟩ proof == none
-- Only the walk is left.
#guard house.hint? ⟨0,["key"]⟩ {facts := [[]], places := [1]} == some ⟨[.go 1],1,none⟩
#guard house.hint? ⟨0,[]⟩ {facts := [[]], places := [1]} == some ⟨[.go 2,.take "key"],2,some "key"⟩
-- A map that does not fit `roams` gives no hint and no list.
def oneWay : AreaMap Nat String := {house with doors := [⟨0,1,[],[],[]⟩]}
#guard oneWay.hint? ⟨0,[]⟩ proof == none
#guard oneWay.unguided 0 proof == none
#guard house.unguided 0 proof == some []

#guard (house.losing ["key"]).reaches? 0 proof == some false
#guard (house.losing ["stone"]).reaches? 0 proof == some true

/-- Follow the hints to the goal. The number is the count of hints. -/
def follow {P F : Type} [DecidableEq P] [DecidableEq F] [Hashable P] [Hashable F] (m : AreaMap P F) (goal : Goal P F) : Nat → Spot P F → Option Nat
  | 0, _ => none
  | n+1, s => if goal.met s then some 0 else do
    let h ← m.hint? s goal
    let c ← ({m.system s.place s.held with initial := s} : System _ _ Empty).replay h.path
    return (← follow m goal n c.state) + 1
#guard follow house proof 9 ⟨0,[]⟩ == some 4

/-- Three rooms, five facts and eight finds. A fact can close another one for good. -/
def random (seed : Nat) : AreaMap Nat Nat × Goal Nat Nat :=
  let n (i most : Nat) : Nat := (hash (seed,i)).toNat % most
  ({places := [0,1,2]
    doors := both 0 1 (if n 1 2 = 0 then [n 2 5] else []) ++ both 1 2 (if n 3 2 = 0 then [n 4 5] else [])
    finds := (List.range 8).map fun i => ⟨n (10+i) 3,n (20+i) 5,if n (30+i) 2 = 0 then [n (40+i) 5] else [],if n (50+i) 3 = 0 then [n (60+i) 5] else []⟩},
   {facts := [[n 5 5,n 6 5]], places := if n 7 2 = 0 then [n 8 3] else []})

-- On 600 random maps the hints lead to the goal exactly when the goal is in reach.
#guard (List.range 600).all fun seed => let (m,g) := random seed; (follow m g 9 ⟨0,[]⟩).isSome == (m.reaches? 0 g == some true)
-- The sample has both kinds, and many maps in which a player can also ruin the case.
#guard 150 < ((List.range 600).filter fun seed => let (m,g) := random seed; m.reaches? 0 g == some true).length
#guard 150 < ((List.range 600).filter fun seed => let (m,g) := random seed; m.reaches? 0 g == some false).length
#guard 40 < ((List.range 3000).filter fun seed => let (m,g) := random seed; m.reaches? 0 g == some true && m.alwaysReaches? 0 g == some false).length
#guard (List.range 200).all fun seed => let (m,g) := random seed; m.unguided 0 g == some []
end GamelibTest.AreaMapHint
