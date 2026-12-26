import Gamelib.Simulation.Bout.Frames
import Gamelib.Verification.LoopRoute
import Gamelib.Verification.Reachability.Peak

/-! Combos of a fighting game: rows of hits from which the rival cannot escape. Find the strongest combo, an endless combo and the time that a person has for each input.

The search plays each hit in the engine, so cancels, links, stun decay, damage scaling, pushes, walls and flights follow the rules of the game. It tries the moves of `Link` lists that you give. A combo that needs other waits is not found. -/

namespace Gamelib.Bout
variable (r : Rules)

/-- The next hit of a combo: a move, `wait` ticks later than possible, and the way to go in the meantime. -/
structure Link where
  move : Nat
  wait : Nat := 0
  go : Int := 0
  deriving Repr, DecidableEq, Inhabited, Hashable

/-- Play up to the next hit. `none` means that the rival is free before, that no contact comes, or that `most` ticks pass. -/
def Rules.link (s : Scene) (l : Link) (most : Nat := 200) : Option Scene := go most l.wait false s
where go : Nat → Nat → Bool → Scene → Option Scene
  | 0,_,_,_ => none
  | k+1,wait,used,t =>
    let can := !used && r.ready t.a l.move
    let use := can && wait = 0
    let n := r.step t {go := if used then 0 else l.go,use := if use then some l.move else none} {}
    if n.b.taken = s.b.taken+1 && (s.b.taken = 0 || n.b.opened = s.b.opened) then some n
    else if n.b.taken < s.b.taken then none
    else go k (if can then wait-1 else wait) (used || use) n

/-- The row of hits from a scene. All of them belong to one combo. -/
def Rules.chain (s : Scene) (l : List Link) : Option Scene := l.foldlM r.link s
/-- The game as a system with one input for each hit. -/
def Rules.combos (s : Scene) : System Scene Link Empty := ⟨s,fun t l => (r.link t l).map (⟨·,[]⟩)⟩
/-- The greatest damage of one combo and its links. `exact` proves the search complete for these links. A `depth` below the longest combo gives `cutoff`. -/
def Rules.strongest (s : Scene) (links : List Link) (depth : Nat := 40) : PeakResult Nat Link := (r.combos s).peak links depth fun t => t.b.harm - s.b.harm
/-- The damage and the links of an exact search. -/
def Rules.best? (s : Scene) (links : List Link) (depth : Nat := 40) : Option (Nat × List Link) := match r.strongest s links depth with | .exact v path => some (v,path) | _ => none

/-- After this number of hits no later hit differs: the stun is zero or does not fall. -/
def Rules.settled : Nat := if r.decay = 0 then 2 else (r.cast.foldl (fun n b => b.moves.foldl (fun n m => max n m.blow.hit) n) 0)/r.decay + 3
/-- Forget what has no effect on the next hit: damage, counters and, on an open stage, the place. Damage stays if it changes the flights. -/
def Rules.core (s : Scene) : Scene :=
  let clean (f : Fighter) : Fighter := {f with harm := if r.growth = 0 then 0 else f.harm,opened := 0,run := 0,worst := 0,taken := min r.settled f.taken}
  let d := if r.wall.isNone && r.ground.isNone then s.a.x else 0
  let move (f : Fighter) : Fighter := {f with x := f.x-d,shot := f.shot.map fun s => {s with x := s.x-d}}
  ⟨move (clean s.a),move (clean s.b),0⟩
/-- Find an endless combo, or the most hits of a combo. `unbounded` gives the way into the loop and the loop itself. `longest` proves that no combo of these links has more hits. -/
def Rules.endless (s : Scene) (links : List Link) (depth : Nat := 40) : RunResult Link :=
  (⟨r.core s,fun t l => (r.link t l).map fun n => ⟨r.core n,[]⟩⟩ : System Scene Link Empty).longestRun (fun _ _ _ => true) links depth

/-- The ticks by which each hit of a row can come later, up to `most`, without an end of the combo. A person needs some spare ticks for each input. The first hit has no limit and is not in the list. -/
def Rules.slack (s : Scene) (l : List Link) (most : Nat := 30) : Option (List Nat) := do
  let first :: rest := l | some []
  let (_,out) ← rest.foldlM (init := (← r.link s first,[])) fun (t,out) k => do
    let n ← r.link t k
    let spare := ((List.range most).takeWhile fun w => (r.link t {k with wait := k.wait+w+1}).isSome).length
    return (n,spare :: out)
  return out.reverse

/-- Each prefix of a combo is a combo. -/
theorem chain_prefix {s e : Scene} {l k : List Link} (h : r.chain s (l ++ k) = some e) : (r.chain s l).isSome := by
  unfold Rules.chain at *
  rw [List.foldlM_append] at h
  cases hl : List.foldlM r.link s l with
  | none => rw [hl] at h; cases h
  | some _ => rfl

end Gamelib.Bout
