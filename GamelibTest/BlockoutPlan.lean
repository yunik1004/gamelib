import Gamelib.Space.Blockout.Plan

namespace GamelibTest.BlockoutPlan
open Gamelib Blockout

inductive Place where | hall | study | attic | yard deriving DecidableEq, Repr, Hashable
open Place
private def house : Plan Place String := {
  rooms := [⟨hall,{},⟨8,6,3⟩⟩,⟨study,⟨8,0,0⟩,⟨6,6,3⟩⟩,⟨attic,⟨0,6,0⟩,⟨8,6,3⟩⟩,⟨yard,⟨8,6,0⟩,⟨6,6,3⟩⟩]
  doors := [{at_ := ⟨8,3,0⟩, width := 2},{at_ := ⟨4,6,0⟩, width := 2, without := ["bell"]},
    {at_ := ⟨11,6,0⟩, width := 2, needs := ["key"], into := some yard}] }
private def walk (held : List String) (from_ : Place := hall) := house.reached {solids := (house.solids held).toArray} from_
#guard house.issues == []
#guard ({solids := (house.solids []).toArray} : Blockout).issues == []
#guard house.links == [⟨hall,study,[],[],[]⟩,⟨study,hall,[],[],[]⟩,⟨hall,attic,[],["bell"],[]⟩,⟨attic,hall,[],["bell"],[]⟩,⟨study,yard,["key"],[],[]⟩]
-- The walls stop a walker exactly where the area map has no open link.
#guard walk [] == [hall,study,attic] && walk ["key"] == [hall,study,attic,yard]
#guard walk ["bell"] == [hall,study] && walk ["bell"] attic == [attic]
#guard (house.only [hall,study]).reached {solids := ((house.only [hall,study]).solids ["key"]).toArray} hall == [hall,study]
-- Two doors in one hole would block each other. Next to each other they are fine.
private def pairs (y : Float) (second : Place := study) : List (Plan.Issue Place) := ({house with doors :=
  [{at_ := ⟨8,2,0⟩,needs := ["key"]},{at_ := ⟨8,y,0⟩,needs := ["pick"],into := some second}]} : Plan Place String).issues
#guard pairs 2 == [.sameHole 0 1] && pairs 3.5 == [.sameHole 0 1] && pairs 3.6 == [] && pairs 4 == []
#guard ({house with doors := [{at_ := ⟨8,3,0⟩},{at_ := ⟨4,6,0⟩}]} : Plan Place String).issues == []
-- A door outside a shared wall, a door in a corner, a wrong target, two overlapping rooms and a repeated room.
#guard ({house with doors := [{at_ := ⟨4,3,0⟩},{at_ := ⟨8,0.5,0⟩},{at_ := ⟨0,3,0⟩},{at_ := ⟨8,3,0⟩,into := some yard},{at_ := ⟨8,3,0⟩,height := 4}]} : Plan Place String).issues ==
  [.badDoor 0,.badDoor 1,.badDoor 2,.badDoor 3,.badDoor 4]
#guard ({rooms := [⟨hall,{},⟨8,6,3⟩⟩,⟨study,⟨7,0,0⟩,⟨6,6,3⟩⟩],doors := []} : Plan Place String).issues == [.overlap hall study]
#guard ({rooms := [⟨hall,{},⟨8,6,3⟩⟩,⟨hall,⟨0,0,3⟩,⟨8,0.4,3⟩⟩],doors := []} : Plan Place String).issues == [.repeated hall,.badRoom hall]
end GamelibTest.BlockoutPlan
