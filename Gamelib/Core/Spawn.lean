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

private unsafe def spawnUnsafe {A : Type} (f : Unit → A) (prio : Task.Priority := .default) : Task A :=
  -- The first action needs `f`, so the compiler cannot read the stream once for all calls.
  unsafeBaseIO do
    let to ← (fun _ : Unit → A => IO.getStderr) f
    BaseIO.asTask (withErrors to (force f)) prio

/-- The same task as `Task.spawn`. Its messages go to the error stream of the caller. -/
@[implemented_by spawnUnsafe]
def spawn {A : Type} (f : Unit → A) (prio : Task.Priority := .default) : Task A := Task.spawn f prio

@[simp] theorem get_spawn {A : Type} (f : Unit → A) (prio : Task.Priority) : (spawn f prio).get = f () := rfl

end Gamelib
