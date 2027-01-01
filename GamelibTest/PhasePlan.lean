import Gamelib.Space.Passage

open Gamelib
namespace PhasePlanTest

def corridor (closed : Bool) : FloorPlan :=
  ⟨⟨0,0,3,1⟩, if closed then [⟨1,0,1,1⟩] else []⟩

def doors : PhasePlan (Fin 3) := .periodic (fun t : Fin 3 => corridor (t == 0))
def moves : List GridMove := [.east 1,.wait]

#guard doors.route (1,1) (0,0,0) (2,0) moves 2 == .cutoff
#guard doors.route (1,1) (0,0,0) (2,0) moves 3 == .found [.wait,.east 1,.east 1]
#guard doors.route (1,1) (0,0,0) (2,0) [.east 1] 3 == .unreachable
#guard doors.route (1,1) (1,0,0) (2,0) moves 2 == .found [.east 1,.east 1]
#guard doors.follow (1,1) (2,0,0) [.east 1] == none
#guard doors.follow (1,1) (2,1,0) [.wait] == none
#guard doors.follow (1,1) (2,0,0) [.east 2] == some (0,2,0)
#guard doors.follow (1,1) (0,0,0) [.east 2] == none
#guard doors.follow (1,1) (0,1,0) [] == none
#guard doors.route (1,1) (0,0,0) (1,0) moves 2 == .found [.wait,.east 1]
#guard doors.route (2,1) (1,0,0) (1,0) moves 1 == .found [.east 1]
#guard doors.route (2,1) (2,0,0) (1,0) moves 3 == .unreachable

-- Landing on the left plate opens the gate for the rest of the path.
def plate : PhasePlan Bool where
  layout active := ⟨⟨0,0,4,1⟩, if active then [] else [⟨2,0,1,1⟩]⟩
  update active _ _ q := active || q == (0,0)

#guard plate.route (1,1) (false,1,0) (3,0) [.east 2,.wait] 4 == .unreachable
#guard plate.route (1,1) (false,1,0) (3,0) [.east 3,.west 1] 2 == .found [.west 1,.east 3]

-- Compute exact arrival times by propagating occupied cells one tick at a time.
private def free (mask t x : Nat) := !mask.testBit (3 * (t % 3) + x)

private def firstArrival (mask t : Nat) (frontier : List Nat) : Nat → Option Nat
  | 0 => if frontier.contains 2 then some 0 else none
  | fuel+1 =>
    if frontier.contains 2 then some 0 else
    let next := [0,1,2].filter fun x =>
      free mask t x && free mask (t+1) x &&
      frontier.any fun y => x ≤ y+1 && y ≤ x+1
    (firstArrival mask (t+1) next fuel).map Nat.succ

private def check (mask : Nat) : Bool :=
  let plan : PhasePlan (Fin 3) := .periodic fun t : Fin 3 =>
    let walls := [0,1,2].filter fun x => !free mask t.val x
    ⟨⟨0,0,3,1⟩,walls.map fun x => ⟨x,0,1,1⟩⟩
  ([0,1,2] : List (Fin 3)).all fun t =>
    let initial := if free mask t.val 0 then [0] else []
    let expected := firstArrival mask t.val initial 9
    match plan.route (1,1) (t,0,0) (2,0) [.east 1,.west 1,.wait] 9 with
    | .found path => expected == some path.length &&
        plan.follow (1,1) (t,0,0) path == some (Fin.ofNat 3 (t.val + path.length),2,0)
    | .unreachable => expected.isNone
    | _ => false

#guard (List.range 512).all check
/-! ## Moving obstacles -/

def crossing : PhasePlan (Fin 2) String :=
  .periodic (fun _ => ⟨⟨0,0,3,4⟩,[]⟩) ["cart"] (anchor := fun phase _ => if phase == 0 then (1,0) else (1,2))

#guard {crossing with obstacles := []}.advance (1,1) (0,0,1) (.east 2) == some (1,2,1)
#guard crossing.advance (1,1) (0,0,1) (.east 2) == none
#guard crossing.advance (1,1) (0,1,1) .wait == none
#guard crossing.advance (1,1) (0,0,1) .wait == some (1,0,1)
#guard crossing.route (1,1) (0,0,1) (2,1) [.east 2,.wait] 2 == .unreachable
#guard crossing.route (1,1) (0,1,0) (1,0) [.wait] 1 == .unreachable
#guard crossing.route (1,1) (0,0,1) (2,1) [.east 2,.north 1,.south 1] 5 ==
  .found [.south 1,.south 1,.east 2,.north 1,.north 1]

def narrow : PhasePlan (Fin 2) String :=
  {crossing with layout := fun _ => ⟨⟨0,0,3,3⟩,[]⟩}
#guard narrow.route (1,1) (0,0,1) (2,1) [.east 2,.north 1,.south 1] 18 == .unreachable

def swap : PhasePlan (Fin 2) String :=
  { crossing with anchor := fun phase _ => if phase == 0 then (2,1) else (0,1) }

#guard swap.conflicts (1,1) (0,0,1) (1,2,1) == [("cart",1/4,3/4)]
#guard swap.conflicts (1,1) (0,0,0) (1,2,0) == []
#guard swap.conflicts (1,1) (0,0,1) (1,1,1) == [("cart",1/3,1)]
#guard swap.conflicts (2,1) (0,0,1) (1,0,1) == [("cart",0,1)]

-- Two adjacent actors moving together keep their shared edge.
def convoy : PhasePlan (Fin 2) String :=
  { crossing with anchor := fun phase _ => if phase == 0 then (1,1) else (2,1) }
#guard convoy.advance (1,1) (0,0,1) (.east 1) == some (1,1,1)

private def cells : List Point2 := (List.range 9).map fun i => (i%3,i/3)

-- Relative speeds are integers from -4 through 4. Every boundary time
-- is a multiple of 1/12, so the twelve open intervals suffice.
private def checkPair (p q r s : Point2) : Bool :=
  let pos := fun (t a b : Nat) => (24-t)*a+t*b
  let expected := (List.range 12).any fun k =>
    let t := 2*k+1
    let overlap := fun (a b : Nat) => a < b+24 && b < a+24
    overlap (pos t p.1 q.1) (pos t r.1 s.1) &&
      overlap (pos t p.2 q.2) (pos t r.2 s.2)
  let world := { crossing with anchor := fun phase _ => if phase == 0 then r else s }
  (world.contact (1,1) (0,p) (1,q) "cart").isSome == expected

#guard cells.all fun p => cells.all fun q => cells.all fun r => cells.all (checkPair p q r)

-- An obstacle on the start leaves no path, also not an empty one.
#guard crossing.follow (1,1) (0,1,0) [] == none && crossing.follow (1,1) (0,0,0) [] == some (0,0,0)
#guard crossing.route (1,1) (0,1,0) (1,0) [.wait] 9 == .unreachable && crossing.route (1,1) (0,0,0) (0,0) [.wait] 0 == .found []

example {s t : Fin 2 × Point2} {path : List GridMove} (h : crossing.follow (1,1) s path = some t) :
    t.1.val = (s.1.val + path.length) % 2 := PhasePlan.periodic_arrival h

end PhasePlanTest
