import Gamelib.Time.Schedule.Window

namespace GamelibTest.WindowBefore
open Gamelib

private def atZero := Window.mk 0 1
private def atThree := Window.mk 3 4
private def early := Window.mk 0 3
private def late := Window.mk 2 4

#guard atZero.strictlyBefore? atZero == some false
#guard early.strictlyBefore? atThree == some true
#guard atThree.strictlyBefore? early == some false
#guard early.strictlyBefore? late == none
#guard late.strictlyBefore? early == some false
#guard early.strictlyBefore? early == none
#guard atZero.strictlyBefore? early == none
#guard early.strictlyBefore? atZero == some false
#guard late.strictlyBefore? atThree == none
#guard atThree.strictlyBefore? late == some false

-- Each interval uses ticks from zero through seven.
private def windows : List Window :=
  (List.range 8).flatMap fun start =>
    (List.range 9).filterMap (Window.ofBounds? start)

private def enumerate (a b : Window) : Option Bool :=
  let xs := (List.range 8).filter a.active
  let ys := (List.range 8).filter b.active
  let answers := xs.flatMap fun x => ys.map fun y => decide (x < y)
  match answers.eraseDups with
  | [answer] => some answer
  | _ => none

#guard windows.length == 36
#guard windows.all fun a => windows.all fun b =>
  a.strictlyBefore? b == enumerate a b

private def big : Nat := 2 ^ 100
private def long := Window.mk 0 big
private def last := Window.mk (big - 1) big
private def nextTick := Window.mk big (big + 1)

#guard long.strictlyBefore? nextTick == some true
#guard long.strictlyBefore? last == none
#guard last.strictlyBefore? long == some false

end GamelibTest.WindowBefore
