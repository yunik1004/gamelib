import Gamelib.Core.Spawn
import Lean

/-! Run changed samples in their own threads, with a clock that counts processor time and a limit for memory.
`Gamelib.Tactic.Brief.Probe` uses this, because a change can make a search endless. -/

namespace Gamelib.DesignDoc.Brief.Probe
open Lean

private unsafe def runUnsafe (env : Environment) (opts : Options) (name : Name) : Option Bool :=
  match env.evalConst Bool opts name with | .ok b => some b | .error _ => none
@[implemented_by runUnsafe]
private opaque run (env : Environment) (opts : Options) (name : Name) : Option Bool

/-- The answer of a changed sample, and whether the run wrote an error message. -/
structure Answer where
  holds : Option Bool
  noisy : Bool

/-- A changed sample that runs. `stop` tells its sweeps that nobody needs the answer. -/
structure Run where
  answer : Task Answer
  stop : IO.Ref Bool

@[noinline] private def answer (env : Environment) (opts : Options) (name : Name) : BaseIO (Option Bool) := do
  return run env opts name

/-- Run a changed sample in its own thread. A read outside of a list prints a long message each time, so the messages only set a mark. -/
def launch (env : Environment) (opts : Options) (name : Name) : BaseIO Run := do
  let stop ← IO.mkRef false
  let answer ← BaseIO.asTask (prio := .dedicated) do
    let mark ← IO.mkRef false
    let quiet : IO.FS.Stream := {
      flush := pure (), read := fun _ => pure .empty, write := fun b => do
        if !b.isEmpty then mark.set true else if ← stop.get then throw (.userError "stopped")
      getLine := pure "", putStr := fun _ => mark.set true, isTty := pure false}
    let holds ← withErrors quiet (answer env opts name)
    return ⟨holds,← mark.get⟩
  return ⟨answer,stop⟩
/-- A changed sample that runs: its definition, the change and the answer. -/
abbrev Job := Name × String × Run

/-- The memory of this process in megabytes. It is 0 on a system without `/proc`. -/
def memory : BaseIO Nat := do
  match ← (IO.FS.readFile "/proc/self/status").toBaseIO with
  | .error _ => return 0
  | .ok text =>
    let line := (text.splitOn "VmRSS:").getD 1 ""
    return ((line.toList.dropWhile (!·.isDigit)).takeWhile (·.isDigit)).foldl (fun n c => 10*n + (c.toNat - 48)) 0 / 1024

/-- A clock for a busy computer. Its thread works all the time and counts the milliseconds that it really gets on a
processor. If the computer is busy, the clock is slow, just as the changes are slow. So the load of the computer does not
decide which change is late. The clock is never slower than a thirtieth of the real time, so each wait ends.
Without `/proc` it shows the real time. -/
structure Clock where
  time : IO.Ref Nat
  stop : IO.Ref Bool

/-- Milliseconds that this thread has spent on a processor. -/
private def worked : BaseIO (Option Nat) := do
  match ← (IO.FS.readFile "/proc/thread-self/schedstat").toBaseIO with
  | .error _ => return none
  | .ok text => return ((text.splitOn " ").head?.bind (·.toNat?)).map (·/1000000)

def Clock.start : BaseIO Clock := do
  let clock : Clock := ⟨← IO.mkRef 0,← IO.mkRef false⟩
  let tick : BaseIO Unit := do
    let real ← IO.monoMsNow
    let own ← worked
    while !(← clock.stop.get) do
      let past := (← IO.monoMsNow) - real
      match own,← worked with
      -- A system that does not count gives zero all the time.
      | some a,some b =>
        if b = 0 && 1000 < past then clock.time.set past else clock.time.set (max (b-a) (past/30))
      | _,_ =>
        IO.sleep 1
        clock.time.set past
  let _ ← BaseIO.asTask tick .dedicated
  return clock

def Clock.now (c : Clock) : BaseIO Nat := c.time.get
/-- What all samples of one check share. `patience` is in seconds and `most` in megabytes. -/
structure Host where
  clock : Clock
  patience : Nat
  most : Nat
  /-- The changed samples that perhaps still run. -/
  jobs : IO.Ref (Array Job)

/-- Whether the process needs more memory than the check allows. -/
def Host.heavy (h : Host) : BaseIO Bool := return h.most < (← memory)

/-- Count the changes that still run, so that the check does not start more and more of them. -/
def Host.running (h : Host) : BaseIO Nat := do
  let left ← (← h.jobs.get).filterM fun (_,_,job) => return !(← IO.hasFinished job.answer)
  h.jobs.set left
  return left.size

/-- Nobody needs these answers. Their sweeps end soon, and a search without a sweep goes on. -/
def quit (jobs : Array Job) : BaseIO Unit := for (_,_,job) in jobs do job.stop.set true

/-- Wait for one answer until the clock shows `stop`. Return true if the memory ended the wait. -/
private def Host.await (h : Host) (job : Run) (stop : Nat) : BaseIO Bool := do
  let mut look ← IO.monoMsNow
  while !(← IO.hasFinished job.answer) && (← h.clock.now) < stop do
    IO.sleep 2
    if look + 100 ≤ (← IO.monoMsNow) then
      look ← IO.monoMsNow
      if ← h.heavy then return true
  return false

/-- What a batch of changed samples showed. -/
structure Batch where
  /-- The first change that makes the sample fail without an error message. -/
  failed : Option String := none
  /-- The first change that makes the sample fail with an error message. -/
  shaken : Option String := none
  /-- The definitions with a change that gave no answer in time. -/
  late : Array Name := #[]
  /-- The memory ended the wait. -/
  heavy : Bool := false

/-- Wait for the answers of the changed samples in their order, at most until the clock shows `stop`.
The order does not depend on which answer comes first. -/
def Host.settle (h : Host) (jobs : Array Job) (stop : Nat) : BaseIO Batch := do
  let mut b : Batch := {}
  for (c,text,job) in jobs do
    if !b.heavy then b := {b with heavy := ← h.await job stop}
    if ← IO.hasFinished job.answer then
      let a := job.answer.get
      if a.holds == some false then
        if a.noisy then b := {b with shaken := b.shaken <|> some text} else
          quit jobs
          return {b with failed := some text}
    else b := {b with late := b.late.push c}
  return b

/-- The milliseconds that one batch gets: at least `patience` seconds, and three times the time of the sample without a
change. -/
def Host.pace (h : Host) (own : Run) (start : Nat) : BaseIO Nat := do
  let _ ← h.await own (start + 15000*h.patience)
  return max (1000*h.patience) (3*((← h.clock.now) - start))

end Gamelib.DesignDoc.Brief.Probe
