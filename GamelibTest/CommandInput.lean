import Gamelib.Interaction.CommandInput

/-! Motion inputs and charge inputs, and the gestures of a spell game with other directions. -/

namespace GamelibTest.CommandInput
open Gamelib Gamelib.CommandInput

/-! ## Directions as the numbers of a keypad -/

inductive Act where | jab | wave | rise | storm | boom | flash deriving Repr, BEq, DecidableEq
private def on (l : List Nat) : List (Stroke Nat) := l.map fun d => {any := [d]}
private def back (n : Nat) : Stroke Nat := {any := [4,1],hold := n}
private def table : List (Command Nat Char Act) := [
  {move := .storm,path := on [2,3,6,2,3,6],button := 'P',within := 32},{move := .boom,path := [back 40,{any := [6]}],button := 'P',within := 12},
  {move := .rise,path := on [6,2,3],button := 'P',tail := 1},{move := .wave,path := on [2,3,6],button := 'P'},{move := .jab,button := 'P'},
  {move := .flash,path := [{any := [2,1],hold := 40},{any := [8,7,9]}],button := 'K',within := 12}]
private def get (l : List (Nat × Nat)) (b : Char := 'P') : Option Act := answer table (tape l b)
#guard get [(2,3),(3,3),(6,2)] == some .wave && get [(6,3),(2,2),(3,3)] == some .rise && get [(2,3),(3,2),(6,3),(2,3),(3,3),(6,2)] == some .storm
-- A wave after a walk stays a wave. Without the short tail of the rise it would be a rise.
#guard get [(6,20),(2,3),(3,3),(6,2)] == some .wave
#guard (mistaken table 3 [(6,20)]).isEmpty && mistaken (table.map fun c => {c with tail := 8}) 3 [(6,20)] == [(.wave,some .rise)]
-- Slow and broken inputs give the plain move.
#guard get [(2,3),(3,3),(6,20)] == some .jab && get [(2,4),(6,2)] == some .jab && get [(5,1)] 'K' == none
-- A charge needs its whole time. Both directions of the list keep it, and a break ends it.
#guard get [(4,40),(6,2)] == some .boom && get [(4,39),(6,2)] == some .jab && get [(4,20),(1,20),(6,2)] == some .boom && get [(4,20),(5,1),(4,20),(6,2)] == some .jab
#guard get [(4,90),(5,9),(6,2)] == some .boom && get [(4,90),(5,10),(6,2)] == some .jab && get [(1,60),(8,1)] 'K' == some .flash
-- A short tap back after the charge does not lose it.
#guard get [(4,40),(5,2),(4,1),(6,2)] == some .boom
-- The order of the table matters: the short command hides the long one.
#guard mistaken table 3 == [] && (mistaken table.reverse 3).contains (.storm,some .jab)
#guard (table.map (slowest table)).take 4 == [6,11,7,7]
-- All presses of a recording count.
#guard moves table (tape [(2,3),(3,3),(6,2)] 'P' ++ tape [(5,20)] 'P') == [(7,.wave),(27,.jab)]

/-! ## A wand that draws strokes, with directions of a type -/

inductive Way where | up | down | left | right deriving Repr, BEq, DecidableEq
private def spells : List (Command Way Unit String) := [{move := "door",path := [⟨[.up],5⟩,⟨[.right],5⟩,⟨[.down],5⟩],button := (),within := 60,tail := 20},{move := "light",path := [⟨[.up],5⟩],button := (),within := 60,tail := 20}]
#guard answer spells (tape [(.up,6),(.right,9),(.down,5)] ()) == some "door" && answer spells (tape [(.up,6),(.right,9)] ()) == some "light" && answer spells (tape [(.right,9)] ()) == none

example : found (on [6,3,2]) [6,6,3,5,2] = true ↔ Done (on [6,3,2]) [6,6,3,5,2] := found_iff ..

end GamelibTest.CommandInput
