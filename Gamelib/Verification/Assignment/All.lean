/-! List every placement of items in slots, with one item for each slot. The list grows fast: use it for small cases.
Use `Assignment.solve` to find one placement. -/

namespace Gamelib

/-- Enumerate assignments with one legal destination per item and capacity one per slot. -/
def allocations {I S : Type} [DecidableEq S] (allowed : I → List S) :
    List I → List (List (I × S))
  | [] => [[]]
  | x :: xs =>
    let slots := (allowed x).eraseDups
    if slots.isEmpty then [] else
    (allocations allowed xs).flatMap fun a =>
      let occupied := a.map Prod.snd
      slots.filterMap fun s =>
        if occupied.contains s then none else some ((x,s)::a)

end Gamelib
