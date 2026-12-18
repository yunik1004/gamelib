import Gamelib.Interaction.Buffer
import Gamelib.Presentation.Assembly.Slot
import Gamelib.Simulation.Combat.Feedback

/-! Replay a buffered slash from the held weapon through contact and feedback. -/

namespace GamelibTest.CombatLoadout
open Gamelib Gamelib.Combat

private inductive Channel where
  | pose | spark | sound
  deriving DecidableEq, Repr

private def bank : Catalog Nat Channel :=
  ⟨[(10,[.pose]),(11,[.spark]),(12,[.sound]),(13,[.pose]),(14,[.sound])]⟩

private abbrev Model := Visual String String Nat
private abbrev Rig := Assembly Nat String Model
private def rig (tint : Nat := 0x42BFFF) (socket : String := "right")
    (mesh : String := "humanoid") : Rig :=
  [⟨⟨0,"fighter",⟨mesh,"cloth",0x112233⟩⟩,[⟨socket,1⟩]⟩,
   ⟨⟨1,"blade",⟨"sabre","steel",tint⟩⟩,[]⟩]

private structure Fighter where
  hp : Nat := 10
  guarding : Bool := false
  stunnedUntil : Nat := 0
  immuneUntil : Nat := 0
  deriving Repr, DecidableEq

private def slash : Combat.Action := ⟨2,2,3,[⟨2,3,by decide⟩]⟩
private def swing : Animation Nat Rect :=
  ⟨[⟨1,1,1,3,1⟩,⟨2,1,1,3,1⟩,⟨3,1,1,3,1⟩,⟨4,1,1,3,1⟩]⟩

-- Requests wait for both the previous swing's recovery and the attacker's stun.
private def inputGame (actor : Fighter) : Gamelib.System Nat (Timed Nat Unit) Nat where
  initial := actor.stunnedUntil
  step ready event :=
    if event.atTime < ready then none
    else some ⟨event.atTime + slash.duration,[event.atTime]⟩

private def starts (actor : Fighter) (buttons : Timeline Nat (InputBuffer.Input Unit)) := do
  let replay ← (InputBuffer.system (inputGame actor) (fun _ => 2) 1).replay buttons
  return replay.signals.flatMap InputBuffer.Report.signals

private def resolve (parts : Rig) (defender : Fighter) (x : Nat) (start : Nat)
    (cancel : Option Nat := none) (sound : Nat := 12) := do
  let actor ← parts.resolve 0 []
  guard (actor.content.geometry == "humanoid")
  let some weapon ← (parts.readSlot ⟨0,[]⟩ "right").toOption | none
  let checks : List (VisualRule Nat String String Nat) :=
    [.id 1,.geometry "sabre",.material "steel",.color 0x42BFFF]
  guard (checks.all (·.accepts weapon))
  let requests : List (Nat × Channel) :=
    if defender.guarding then [(13,.pose),(14,.sound)]
    else [(10,.pose),(11,.spark),(sound,.sound)]
  let slots ← (bank.bindSlots requests).toOption
  let binding : HitFeedback bank Nat Fighter := {
    update := fun h hit =>
      let t := start + hit.atTime
      if h.guarding then {h with stunnedUntil := t+1}
      else {h with hp := h.hp-3,stunnedUntil := t+4,immuneUntil := t+6}
    responses := fun _ => slots.map fun slot => {slot}
  }
  let samples : Timeline Nat (Contact Nat) := swing.frames.filterMap fun (frame : Timed Nat Rect) =>
    if start + frame.atTime < defender.immuneUntil then none
    else some ⟨frame.atTime,7,frame.event,⟨x,1,1,1⟩⟩
  return (slash.feedback samples binding defender cancel).atStart start weapon.id

private def actor : Fighter := {stunnedUntil := 5}
private def buffered := starts actor [⟨3,.submit ()⟩,⟨4,.tick⟩,⟨5,.tick⟩]
private def run (defender : Fighter) := do
  let [start] ← buffered | none
  resolve rig defender 3 start

#guard buffered == some [5]
#guard starts actor [⟨2,.submit ()⟩,⟨5,.tick⟩] == some []
#guard starts actor [⟨5,.submit ()⟩,⟨10,.submit ()⟩,⟨11,.tick⟩,⟨12,.tick⟩] == some [5,12]
#guard (run {}).any fun r =>
  r.state.hp == 7 && r.state.stunnedUntil == 11 && r.state.immuneUntil == 13 &&
  r.hud == [⟨7,(1,7),r.state⟩] &&
  r.cues == [⟨7,(1,7),.pose,10⟩,⟨7,(1,7),.spark,11⟩,⟨7,(1,7),.sound,12⟩] &&
  starts r.state [⟨9,.submit ()⟩,⟨10,.tick⟩,⟨11,.tick⟩] == some [11] &&
  (resolve rig r.state 3 9).any (fun next => next.cues.isEmpty && next.state == r.state)
#guard (run {guarding := true}).any fun r =>
  r.state.hp == 10 && r.state.stunnedUntil == 8 &&
  r.cues == [⟨7,(1,7),.pose,13⟩,⟨7,(1,7),.sound,14⟩]
#guard (run {immuneUntil := 8}).any fun r =>
  r.hud == [⟨8,(1,7),r.state⟩] && r.state.hp == 7
#guard (run {immuneUntil := 9}).any fun r => r.cues.isEmpty && r.state.hp == 10
#guard (resolve rig {} 4 5).any fun r => r.hud.isEmpty && r.cues.isEmpty
#guard (resolve rig {} 3 5 (some 2)).any fun r => r.hud.isEmpty && r.cues.isEmpty
#guard (resolve (rig (mesh := "turret")) {} 3 5).isNone
#guard (resolve (rig 0xFF0000) {} 3 5).isNone
#guard (resolve (rig (socket := "left")) {} 3 5).isNone
#guard (resolve rig {} 3 5 none 11).isNone

end GamelibTest.CombatLoadout
