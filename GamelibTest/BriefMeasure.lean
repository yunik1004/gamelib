import Gamelib.Tactic.Brief.Measure

/-! Measures of a beat from a list of attempts and from the runs of a small world. -/
namespace GamelibTest.BriefMeasure
open Gamelib Gamelib.DesignDoc Gamelib.World Gamelib.World.Check

private def near (x : Option Float) (y : Float) : Bool := x.any fun x => (x-y).abs < 1e-6

/-! ## A list of attempts -/
#guard let m := Flow.measured "run" [{seconds := some 4},{seconds := some 6,falls := 2}] 30
  m.beat == "run" && near m.best 4 && near m.usual 5 && near m.trouble 1 && !m.stuck && m.limit.isNone
-- A search can know a faster way than each player. A slower one changes nothing.
#guard near (Flow.measured "run" [{seconds := some 4}] 30 (some 3)).best 3 && near (Flow.measured "run" [{seconds := some 4}] 30 (some 5)).best 4
-- An attempt without a finish counts with the whole time. A short time makes the beat look faster than it is.
#guard let m (time : Float) := Flow.measured "run" [{seconds := some 4},{}] time
  near (m 10).usual 7 && near (m 30).usual 17 && near (m 10).limit 10 && !(m 10).stuck
-- A player who is out has a fall and no time.
#guard let m := Flow.measured "run" [{seconds := some 4},{out := true}] 10; near m.usual 4 && near m.trouble 0.5 && m.limit.isNone
#guard let m := Flow.measured "run" [{out := true,falls := 1}] 10; m.best.isNone && m.usual.isNone && m.stuck && near m.trouble 2 && m.limit.isNone
-- Nobody finishes, nobody tries.
#guard let m := Flow.measured "run" [{},{}] 10; m.usual.isNone && m.stuck && near m.limit 10
#guard let m := Flow.measured "run" [] 10 (some 3); near m.best 3 && m.trouble.isNone && !m.stuck && m.limit.isNone

/-! ## Runs of a world -/
/-- The rule tells `end` after as many seconds as the seed says, and `fall` each second. Seed 9 never ends, seed 8 is out after two seconds. -/
private def tell : Rule Unit := .of "tell" fun w =>
  let at_ (x : Float) : Bool := x ≤ w.time + 1e-9 && w.time < x + w.tick - 1e-9
  (if [1.5,2.5].any at_ then #[.event {kind := "fall"}] else #[]) ++
  (if w.seed < 8 && at_ w.seed.toFloat then #[.event {kind := "end"}] else #[]) ++ (if w.seed == 8 && at_ 2 then #[.event {kind := "out"}] else #[])
private def game : Game Unit := {rules := tell,start := fun _ => {},limit := 5}
private def measure (seeds : List Nat) : Flow.Measure := (game.look seeds).measure "walk" 5 (·.kind == "end") (·.kind == "fall") (·.kind == "out")
private def close (x : Option Float) (y : Float) : Bool := x.any fun x => (x-y).abs < 0.1
-- The fall after the finish of seed 2 does not count.
#guard let m := measure [2,4]; close m.best 2 && close m.usual 3 && near m.trouble 1.5 && m.limit.isNone
#guard let m := measure [2,9]; close m.usual 3.5 && near m.limit 5
#guard let m := measure [8]; m.stuck && m.usual.isNone && m.limit.isNone

end GamelibTest.BriefMeasure
