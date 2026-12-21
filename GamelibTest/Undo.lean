import Gamelib.Simulation.Undo

namespace GamelibTest.Undo
open Gamelib

private def empty := Undo.start 2 "floor"
private def first := empty.record "belt"
private def full := (first.record "splitter").record "lift"
private def back := full.undo?.bind Undo.undo?

#guard empty.undo?.isNone && empty.redo?.isNone
#guard ((Undo.start 0 3).record 4) == Undo.start 0 4
#guard (first.record "belt").past == ["belt","floor"]
#guard full.past == ["splitter","belt"]
#guard back.map Undo.current == some "belt"
#guard (back.bind Undo.undo?).isNone
#guard (back.bind Undo.redo?).bind Undo.redo? == some full
#guard (back.map (·.record "rail")).any fun h => h.past == ["belt"] && h.redo?.isNone
#guard ((Undo.start 0 3).recordIfChanged 3) == Undo.start 0 3
#guard ((Undo.start 0 3).recordIfChanged 4) == Undo.start 0 4
#guard full.recordIfChanged "lift" == full
#guard (back.map (·.recordIfChanged "belt")) == back
#guard (back.map (·.recordIfChanged "rail")).any fun h => h.past == ["belt"] && h.redo?.isNone
#guard (back.map (·.record "belt")).any fun h => h.past == ["belt"] && h.redo?.isNone

example (s : Undo Nat) : s.past.length + s.future.length ≤ s.limit := s.bounded
example (s : Undo Nat) (pos : 0 < s.limit) :
    (s.record 7).undo?.map Undo.current = some s.current := s.undo?_record 7 pos
example (s t : Undo Nat) (h : s.undo? = some t) : t.redo? = some s := s.redo?_of_undo? h
example (s t : Undo Nat) (h : s.redo? = some t) : t.undo? = some s := s.undo?_of_redo? h
example (s : Undo Nat) : (s.record 3).redo? = none := s.redo?_record 3
example (s : Undo Nat) (v : Nat) : s.recordIfChanged v = s ↔ v = s.current :=
  s.recordIfChanged_eq_self_iff v
example (s : Undo Nat) (v : Nat) (h : v ≠ s.current) : s.recordIfChanged v = s.record v :=
  s.recordIfChanged_of_ne h
example (s : Undo Nat) (v : Nat) :
    (s.recordIfChanged v).redo? = if v = s.current then s.redo? else none :=
  s.redo?_recordIfChanged v

-- Compare both stacks with a chronological list and a cursor.
-- A rejected command leaves the cursor in place for the next command.
private def check (limit : Nat) (s : Undo Nat) (xs : List Nat) (i : Nat) : Nat → Bool
  | 0 => s.limit == limit && xs[i]? == some s.current &&
         s.past == (xs.take i).reverse && s.future == xs.drop (i+1)
  | n+1 =>
    let older := if i == 0 then s.undo?.isNone && check limit s xs i n
      else s.undo?.any fun t => check limit t xs (i-1) n
    let newer := if i+1 == xs.length then s.redo?.isNone && check limit s xs i n
      else s.redo?.any fun t => check limit t xs (i+1) n
    older && newer && [1,2].all fun v =>
      let appended := xs.take (i+1) ++ [v]
      let retained := appended.drop (appended.length - (limit+1))
      check limit (s.record v) retained (retained.length-1) n &&
        if xs[i]? == some v then check limit (s.recordIfChanged v) xs i n
        else check limit (s.recordIfChanged v) retained (retained.length-1) n

#guard (List.range 4).all fun n => check n (Undo.start n 0) [0] 0 5

end GamelibTest.Undo
