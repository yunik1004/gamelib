import Gamelib.Simulation.Workshop.Audit
import Gamelib.Space.Blockout.Workplace

namespace GamelibTest.BlockoutWorkplace
open Gamelib Blockout Workshop

private def counter (name : String) (x y : Float) (drive : Drive := .still) : Solid := {Solid.box name ⟨x,y,0.65⟩ ⟨1,1,1.3⟩ with drive}
/-- A floor with the cells from zero to four and one row of counters. -/
private def place (more : List Solid := []) (drive : Drive := .still) : Workplace := {
  level := {solids := #[.box "floor" ⟨2,0,-0.5⟩ ⟨5,1,1⟩,counter "crate" 0 1,counter "board" 2 1 drive,counter "hatch" 4 1] ++ more.toArray,runner := {speed := 4}}
  stations := [⟨"crate",.crate "root"⟩,⟨"board",.bench "board"⟩,⟨"hatch",.hatch⟩],starts := [{},⟨4,0,0⟩]}
private def shop : Workshop := {
  stations := [],layout := {},starts := [],time := 400,stream := {every := 100}
  steps := [{name := "cut",at_ := "board",inputs := [("root",1)],output := "cut root",work := 20}],dishes := [{item := "cut root",price := 1,patience := 400}]}
private def cellAt (p : Workplace) (x : Float) : Nat := ((p.places shop).findIdx? fun v => (v.x - x).abs < 0.1).getD 99
private def touch (p : Workplace) (floor station : Nat) : List Float :=
  ((((p.layout 400 20).1.floors.getD floor default).touch.getD station #[]).toList.map fun c => ((p.places shop).getD c {}).x).mergeSort (· ≤ ·)

#guard place.issues == [] && (place.fit shop).issues == [.noBin]
#guard (place.places shop).size == 5 && (place.fit shop).pace == 5 && (place.fit shop).starts == [cellAt place 0,cellAt place 4]
-- A worker reaches a counter from the cell in front of it only.
#guard touch place 0 0 == [0] && touch place 0 1 == [2] && touch place 0 2 == [4]
#guard touch {place with reach := 1.2} 0 1 == [1,2,3] && touch {place with reach := 0.4} 0 1 == []
#guard 0 < ((place.fit shop).engine.play {workers := 1}).served.sum

/-! ## Mistakes -/

#guard ({place with stations := [⟨"oven",.bin⟩]} : Workplace).issues == [.noSolid "oven"]
#guard (place [] (.spin ⟨0,0,1⟩ 20)).issues == [.badDrive "board"]
#guard ({place with islands := [⟨9,0,0⟩]} : Workplace).issues == [.noFloor 2]
#guard (({place with starts := []} : Workplace).fit shop).issues.contains .badLayout

/-! ## A floor that changes -/

-- A high step is no way, although a player of the level could climb it.
#guard (({place with level := {place.level with solids := #[.box "low" ⟨0.5,0,-0.5⟩ ⟨2,1,1⟩,.box "high" ⟨3,0,-0.1⟩ ⟨3,1,1⟩]}} : Workplace).places shop).size == 5
#guard (({place with level := {place.level with solids := #[.box "low" ⟨0.5,0,-0.5⟩ ⟨2,1,1⟩,.box "high" ⟨3,0,-0.1⟩ ⟨3,1,1⟩]},starts := [{}]} : Workplace).places shop).size == 2
-- The board moves to the next cell after ten seconds and back.
private def slide : Drive := .path #[{},{},⟨1,0,0⟩,⟨1,0,0⟩] 20
#guard touch (place [] slide) 0 1 == [2] && (place [] slide).issues == []
#guard let p := place [] slide; let l := (p.layout 400 20).1; 2 < l.spans.size && l.spans[0]? == some (0,0,#[]) &&
  (l.floors.size : Nat) < l.spans.size && (List.range l.floors.size).any fun f => touch p f 1 == [3]
/-- Two decks with a gap at the third cell and something between them. -/
private def gap (between : List Solid) : Workplace :=
  let p := place
  {p with level := {p.level with solids := #[.box "west" ⟨0.5,0,-0.5⟩ ⟨2,1,1⟩,.box "east" ⟨3.5,0,-0.5⟩ ⟨2,1,1⟩] ++ (p.level.solids.toList.drop 1).toArray ++ between.toArray}}
/-- The new cell of a worker on the cell at `x`, for each change of the floor. `none` is a fall. -/
private def fates (p : Workplace) (x : Float) : List (Option Float) :=
  let c := cellAt p x
  ((p.layout 400 20).1.spans.toList.drop 1).map fun (_,_,move) => (move.getD c none).map fun q => ((p.places shop).getD q {}).x
-- A plank falls away after ten seconds. A worker on it falls, and a worker on a deck stays.
private def plank : Workplace := gap [{Solid.box "plank" ⟨2,0,-0.1⟩ ⟨1,1,0.2⟩ with gone := some 10}]
#guard (plank.places shop).size == 5 && fates plank 2 == [none] && fates plank 1 == [some 1]
#guard (gap []).issues == [] && ((gap []).places shop).size == 4 && ((gap []).fit shop).lessons.contains "split floor"
-- A counter slides onto the floor and pushes the worker to the side.
private def press : Workplace := place [{Solid.box "press" ⟨2,-2,0.65⟩ ⟨1,1,1.3⟩ with drive := .path #[{},⟨0,2,0⟩,⟨0,2,0⟩,{}] 80}]
#guard (fates press 2).any fun t => t.any fun x => (x-2).abs == 1
-- A raft carries the worker over open water in steps of one meter.
private def raft : Workplace := {
  level := {solids := #[{Solid.box "raft" ⟨0,0,-0.1⟩ ⟨1,1,0.2⟩ with drive := .path #[{},⟨4,0,0⟩] 8}],runner := {speed := 4}},stations := [],starts := [{}],every := 1}
#guard (raft.places {shop with time := 320}).size == 5
#guard ((raft.layout 160 20).1.spans.toList.drop 1).all fun (_,f,move) =>
  (move.toList.zipIdx.any fun (q,c) => q.any fun q => q != c && (((raft.layout 160 20).1.floors.getD f default).links.size) == 5)
end GamelibTest.BlockoutWorkplace
