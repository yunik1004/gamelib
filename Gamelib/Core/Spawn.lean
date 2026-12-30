import Init.ShareCommon
/-! Start a task that writes its messages to the same place as its caller.

`Task.spawn` always writes to the error stream of the process, for example the message of `a[i]!` for an index outside of the list. `spawn` gives the same value, but the messages follow the caller. So
a check that runs a bad version on purpose can keep all its messages quiet. -/

namespace Gamelib

@[noinline] private def force {A : Type} (f : Unit → A) : BaseIO A := do return f ()

/-- Run `act` with this error stream for the current thread. -/
def withErrors {A : Type} (to : IO.FS.Stream) (act : BaseIO A) : BaseIO A := do
  let old ← IO.setStderr to
  let a ← act
  let _ ← IO.setStderr old
  return a

private unsafe def spawnUnsafe {A : Type} (f : Unit → A) (prio : Task.Priority := .dedicated) : Task A :=
  -- The first action needs `f`, so the compiler cannot read the stream once for all calls.
  unsafeBaseIO do
    let to ← (fun _ : Unit → A => IO.getStderr) f
    BaseIO.asTask (withErrors to (force f)) prio

/-- Nobody needs the answer of this thread any more. A caller says so with an error stream that refuses an empty text, and all tasks from `spawn` use the stream of their caller. The number of the step
has no meaning. It only makes the compiler ask again at each step. -/
@[noinline] def stopped (_step : Nat) : BaseIO Bool := do
  match ← ((← IO.getStderr).write .empty).toBaseIO with
  | .ok _ => return false
  | .error _ => return true

/-- The same task as `Task.spawn`. Its messages go to the error stream of the caller. Each task gets a thread of its own. The shared pool of Lean starts no new thread as long as one of its threads
rests, so many long tasks at once wait there for a few threads. For thousands of short tasks, use `.default`. -/
@[implemented_by spawnUnsafe]
def spawn {A : Type} (f : Unit → A) (prio : Task.Priority := .dedicated) : Task A := Task.spawn f prio

@[simp] theorem get_spawn {A : Type} (f : Unit → A) (prio : Task.Priority) : (spawn f prio).get = f () := rfl

/-- The same value in new memory. Lean counts the users of each object, and tasks that count the users of one object wait for each other. Eight tasks can then be slower than one. So give each task, or
each game, its own copy of the data that it reads often: `let rules := anew rules`. The copy costs time for each record and each list of the value. Texts and functions stay shared. -/
@[noinline] def anew {A : Type} (a : A) : A := ShareCommon.shareCommon' a

@[simp] theorem anew_eq {A : Type} (a : A) : anew a = a := rfl

end Gamelib
