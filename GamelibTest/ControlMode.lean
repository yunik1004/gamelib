import Gamelib.Interaction.ControlMode

namespace GamelibTest.ControlMode
open Gamelib Gamelib.ControlMode

private def press : Hold.Input Nat := .key ⟨1,true⟩
private def release : Hold.Input Nat := .key ⟨1,false⟩
private def other : Hold.Input Nat := .key ⟨2,true⟩

#guard hold.run 1 [] == {}
#guard hold.run 1 [release,press,press,.tick,other] == ⟨true,true⟩
#guard hold.run 1 [press,release,release] == {}
#guard toggle.run 1 [other,release,.tick] == {}
#guard toggle.run 1 [press,press,release,release,other,.tick] == ⟨false,true⟩
#guard toggle.run 1 [press,release,press] == ⟨true,false⟩
#guard toggle.run 1 [press,release,press,release] == {}
#guard toggle.run 1 [press,release,.cancel] == {}
#guard toggle.run 1 [press,release,.cancel,press] == ⟨true,true⟩

private def blocked := [press,.cancel,other,.key ⟨2,false⟩,.tick,press]
#guard [hold,toggle].all fun mode =>
  let s := mode.run 1 blocked
  s == ⟨true,false⟩ && mode.run 1 [.cancel,press] s == s &&
    mode.run 1 [release,press] s == ⟨true,true⟩

example (mode : ControlMode) (events : List (Hold.Input Nat)) (h : release ∉ events) :
    mode.run 1 (.cancel :: events) ⟨true,true⟩ = ⟨true,false⟩ :=
  mode.cancel_until_release 1 events true h

example (events : List (Hold.Input Nat)) :
    (hold.run 1 events).active → (hold.run 1 events).down :=
  hold_active_down 1 events {} id

example (s : State) (mode : ControlMode) :
    mode.step 1 s (.key ⟨1,s.down⟩) = s := mode.step_repeat 1 s

example (active : Bool) :
    toggle.run 1 [press,release] ⟨false,active⟩ = ⟨false,!active⟩ :=
  toggle_click 1 active

example (s : State) (xs ys : List (Hold.Input Nat)) :
    toggle.run 1 (xs ++ ys) s = toggle.run 1 ys (toggle.run 1 xs s) :=
  toggle.run_append 1 xs ys s

end GamelibTest.ControlMode
