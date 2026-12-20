import Gamelib.Presentation.BlendMachine

namespace GamelibTest.BlendMachine
open Gamelib Gamelib.Animation

private def machine : BlendMachine Nat Bool Nat where
  initial := 0
  routes s := if s = 0 then [⟨1,id,2,4⟩,⟨2,id,2,0⟩] else [⟨0,fun _ => true,0,0⟩]
  pose s t b := {position := ⟨s*10,t,b⟩}

private def ready := machine.start.advance 2
private def fade := machine.trigger ready true
#guard machine.trigger (machine.start.advance 1) true == machine.start.advance 1
#guard machine.trigger ready false == ready
#guard fade == ⟨1,0,some (0,2,4)⟩
#guard machine.trigger (fade.advance 3) true == fade.advance 3
#guard (machine.sample fade 8).position == ⟨0,2,8⟩
#guard (machine.sample (fade.advance 2) 8).position == ⟨5,3,8⟩
#guard (machine.sample (fade.advance 4) 8).position == ⟨10,4,8⟩
#guard (fade.advance 3).advance 6 == fade.advance 9
#guard machine.trigger (fade.advance 4) false == machine.start

private def wrist : BlendMachine.Probe Nat := {bone := 3,point := ⟨0,0,0⟩,limit := 2}
private def shoulder := {wrist with bone := 4,limit := 3}
#guard (machine.firstJump? ready true [wrist] 0).isNone
#guard (machine.firstJump? ready true [shoulder,wrist] 4).any fun j =>
  j.tick == 1 && j.probe.bone == 3 && j.before == ⟨0,2,3⟩ && j.after == ⟨5/2,5/2,3⟩
#guard (machine.firstJump? ready true [shoulder] 4).isNone
#guard (machine.firstJump? (fade.advance 4) false [shoulder,wrist] 0).any fun j =>
  j.tick == 0 && j.probe.bone == 4
private def turn : BlendMachine Bool Unit Nat where
  initial := false
  routes _ := [{target := true, accepts := fun _ => true}]
  pose s _ _ := if s then {rotation := {q := ⟨0,0,0,1⟩}} else {}
#guard (turn.firstJump? turn.start () [wrist] 0).isNone
#guard (turn.firstJump? turn.start () [{wrist with point := ⟨1,0,0⟩}] 0).isNone
#guard (turn.firstJump? turn.start () [{wrist with point := ⟨2,0,0⟩}] 0).any fun j =>
  j.tick == 0 && j.after == ⟨-2,0,0⟩

private def allBones (_ _ : Nat) := true
#guard (machine.checkTransition ready true [] allBones).toOption.isNone
#guard (machine.checkTransition fade true [wrist] allBones).toOption.isNone
#guard (machine.checkTransition ready false [wrist] allBones).toOption.isNone
#guard match machine.checkTransition ready true [wrist] (fun s _ => s == 0) with
  | .error (.missingBone 1 3) => true
  | _ => false
#guard (machine.checkTransition ready true [shoulder] allBones).toOption.any Option.isNone
#guard (machine.checkTransition ready true [wrist] allBones).toOption.any Option.isSome
#guard (machine.firstJump? ready true [wrist] 1000000000).any fun j => j.tick == 1

end GamelibTest.BlendMachine
