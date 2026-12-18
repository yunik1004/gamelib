import Gamelib.Interaction.Binding
import Gamelib.Interaction.Contrast
import Gamelib.Interaction.Responsive

/-! Replay a shop session across viewport, control and contrast changes. -/

namespace GamelibTest.AccessibleSession
open Gamelib

inductive Device where
  | keys | pad | touch
  deriving DecidableEq, Repr

structure Player where
  avatar : String
  hp : Nat
  coins : Nat
  stage : Nat
  deriving DecidableEq, Repr

structure Session where
  player : Player
  device : Device := .keys
  width : Nat := 640
  highContrast : Bool := false
  deriving DecidableEq, Repr

inductive Setting where
  | use (device : Device)
  | resize (width : Nat)
  | contrast (high : Bool)

inductive Control where
  | configure (change : Setting)
  | enter | south | tap (pt : Point2)

inductive Action where
  | configure (change : Setting)
  | heal

private def frame (w : Nat) :=
  Breakpoint.place
    [{minWidth := 600,value := {horizontal := .trailing 120,vertical := .leading 60}},
     {minWidth := 160,value := {horizontal := .fill,vertical := .trailing 80}}]
    ⟨0,0,w,320⟩

private def shop? (s : Session) : Option (Panel String Session Unit Action) := do
  let button ← frame s.width
  return {viewport := ⟨0,0,s.width,320⟩,widgets := [
    {id := "heal",frame := button,enabled := fun q => q.player.coins ≥ 2,
     handle := fun _ _ => some .heal}]}

private def style (s : Session) (_ : String) : Option Contrast :=
  if s.highContrast then some ⟨1,0,0,7⟩ else some ⟨1,1/5,1/5,9/2⟩

private def controls : Binding Session Control Action where
  resolve s
    | .configure c => some (.configure c)
    | .enter => if s.device == .keys then some .heal else none
    | .south => if s.device == .pad then some .heal else none
    | .tap p => do
      guard (s.device == .touch)
      (← shop? s).binding.resolve s ⟨(),(),p⟩

private def update (s : Session) : Setting → Session
  | .use d => {s with device := d}
  | .resize w => {s with width := w}
  | .contrast c => {s with highContrast := c}

private def game : Gamelib.System Session Action Nat where
  initial := {player := ⟨"scout",3,6,4⟩}
  step s
    | .configure c => do
      let next := update s c
      guard (shop? next).isSome
      return ⟨next,[]⟩
    | .heal => do
      guard (s.player.coins ≥ 2)
      let p := {s.player with hp := s.player.hp + 1, coins := s.player.coins - 2}
      return ⟨{s with player := p},[p.hp]⟩

private def session := controls.controller game id

-- Every accepted settings-only trace preserves player data and emits no game events.
private theorem settings_preserve (s : Session) (xs : List Setting) (out : Change Session Nat)
    (run : session.runFrom s (xs.map Control.configure) = some out) :
    out.state.player = s.player ∧ out.signals = [] := by
  induction xs generalizing s out with
  | nil => simp [Gamelib.System.runFrom] at run; cases run; simp
  | cons a rest ih =>
    rw [List.map_cons] at run
    obtain ⟨c,last,step,tail,rfl⟩ := session.runFrom_cons_iff.mp run
    change game.step s (.configure a) = some c at step
    simp [game,guard,Option.bind_eq_some_iff] at step
    obtain ⟨_,rfl⟩ := step
    obtain ⟨data,events⟩ := ih _ _ tail
    simp [events,data]
    cases a <;> rfl

private def setup : List Control :=
  [.enter,.configure (.use .pad),.south,.configure (.contrast true),
   .configure (.resize 320),.configure (.use .touch)]

#guard frame 600 == some ⟨480,0,120,60⟩
#guard frame 599 == some ⟨0,240,599,80⟩
#guard (shop? session.initial).any fun p =>
  p.contrastIssues style session.initial == [.low "heal" (1/5) (21/5) (9/2)]
#guard (session.replay setup).any fun c =>
  c.state.player == ⟨"scout",5,2,4⟩ && c.signals == [4,5] &&
    (shop? c.state).any fun p => (p.readable style).test c.state &&
      p.hit c.state (0,240) == some "heal"
private def purchase := setup ++ [.tap (319,319)]
#guard (session.replay purchase).any fun c =>
  c.state == ⟨⟨"scout",6,0,4⟩,.touch,320,true⟩ && c.signals == [4,5,6] &&
    (shop? c.state).any fun p => (p.focusOrder c.state).isEmpty
#guard (session.replay (purchase ++ [.tap (319,319)])).isNone
#guard (session.replay (purchase ++ [.configure (.use .keys),.enter])).isNone
#guard (session.replay (setup ++ [.enter])).isNone
#guard (session.replay (setup ++ [.south])).isNone
#guard (session.replay (setup ++ [.tap (319,239)])).isNone
#guard (session.replay (setup ++ [.tap (320,319)])).isNone
#guard (session.replay (setup ++ [.configure (.resize 159)])).isNone
#guard (session.replay (setup ++ [.configure (.resize 160),.tap (159,240)])).isSome

end GamelibTest.AccessibleSession
