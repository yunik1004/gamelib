import Gamelib.Verification.DialogueKnowledge
import Gamelib.Verification.DialogueReward
import Gamelib.Verification.Save.Commands
import Gamelib.Verification.Save.Loss

/-! Save an expedition at a fork where the navigator may have read a chart.
Restoring the wrong branch can expose a route the crew never learned. -/

namespace GamelibTest.StorySession
open Gamelib Gamelib.Dialogue

private inductive Node | port | fork | cave | home | rescued deriving DecidableEq, Hashable
private inductive Action | read | skip | sail | returnHome | free deriving DecidableEq, Hashable
private inductive Event | studied | landed | medal deriving DecidableEq
private inductive Speaker | navigator | captain deriving DecidableEq

private def voyage (guarded award : Bool) :
    Script Node Bool Action Speaker String Bool Event where
  start := .port
  initial := false
  page
    | .port => .menu .captain "departure" [
        ⟨.read,"chart",.fork,[Effect.update fun _ => true, Effect.emit .studied]⟩,
        ⟨.skip,"leave",.fork,[]⟩]
    | .fork => .menu .navigator "course" [
        ⟨.sail,"reef",.cave,[Effect.require fun knows => !guarded || knows,
          Effect.emit .landed]⟩,
        ⟨.returnHome,"harbor",.home,[]⟩]
    | .cave => .menu .navigator "reef" [
        ⟨.free,"rescue",.rescued,if award then [Effect.emit .medal] else []⟩]
    | .home => .ending .captain "retreat" false
    | .rescued => .ending .captain "reunion" true

private def memory : Knowledge Bool Speaker String Unit where
  knows knows who _ := who == .navigator && knows
  requires _ key := if key == "reef" then [((),true)] else []

private def story := voyage true true
private def actions : List Action := [.read,.skip,.sail,.returnHome,.free]
private def rewards (award : Bool) :=
  (voyage true award).auditReward actions (· == .medal) (fun won _ => won) 4

#guard story.auditKnowledgeIndexed memory 4 == .unreachable
#guard (voyage false true).auditKnowledgeIndexed memory 4 == .found [.choose .skip]
#guard rewards true == .unreachable
#guard rewards false == .found [.choose .read,.choose .sail,.choose .free]

private def save : SaveCodec (Node × Bool) Nat where
  encode s := if s.2 then 1 else 0
  decode
    | 0 => some (.fork,false)
    | 1 => some (.fork,true)
    | _ => none

private def camp (s : Node × Bool) := s.1 == .fork
private def corrupt := {save with encode := fun _ => 1}
private def inputs := actions.map Input.choose
#guard save.readChecked 2 matches .error 2
#guard save.findLoss story.system camp inputs 4 == .unreachable
#guard corrupt.findLoss story.system camp inputs 4 == .found [.choose .skip]

private def play (codec : SaveCodec (Node × Bool) Nat) (path : List (SaveCodec.Command (Input Action))) :=
  ((codec.withReload story.system camp).replay path).map fun out =>
    (story.ending? out.state.1,out.state.2,out.signals)

private def rescue (first : Action) : List (SaveCodec.Command (Input Action)) :=
  [.input (.choose first),.reload,.input (.choose .sail),.input (.choose .free)]

#guard play save [.reload] == none
#guard play save (rescue .read) == some (some true,true,[.studied,.landed,.medal])
#guard play save (rescue .skip) == none
#guard play corrupt (rescue .skip) == some (some true,true,[.landed,.medal])
#guard play save [.input (.choose .skip),.reload,.reload,.input (.choose .returnHome)] ==
  some (some false,false,[])
#guard play save (rescue .read ++ [.input (.choose .free)]) == none

end GamelibTest.StorySession
