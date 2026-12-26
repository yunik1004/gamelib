import Gamelib.Space.AreaMap.Roam

/-! Tell a stuck player the next useful step on a map. The hint is a step that is open now, and the goal stays in reach after it. -/

namespace Gamelib.AreaMap
variable {P F : Type}

/-- The moves of the hint: a walk through open doors, and then one find if `fact` names it. Without a fact the walk itself reaches the goal. -/
structure Hint (P F : Type) where
  path : List (Act P F)
  place : P
  fact : Option F
  deriving Repr, DecidableEq

variable [DecidableEq P] [DecidableEq F] (m : AreaMap P F)

/-- Remove these facts from the map: no find and no door gives them. Use it to ask what the loss of a clue or a key does. -/
def losing (lost : List F) : AreaMap P F where
  places := m.places
  doors := m.doors.map fun d => {d with sets := d.sets.filter (!lost.contains ·)}
  finds := m.finds.filter (!lost.contains ·.grants)

/-- One entry of a finished walk: from `src` the player got a room or facts. -/
private structure Event (P F : Type) where
  src : P
  needs : List F
  room : Option P := none
  facts : List F
  find : Bool := false

/-- Repeat `Tour.settle` and write down each step. -/
private def record (hard : List F) : Nat → Tour P F → List (Event P F) → Tour P F × List (Event P F)
  | 0, t, log => (t,log)
  | n+1, t, log => match t.next? m hard with
    | none => (t,log)
    | some u =>
      let gained := u.held.filter (!t.held.contains ·)
      let event : Option (Event P F) := match u.rooms.find? (!t.rooms.contains ·) with
        | some r => (m.doors.find? fun d => d.dst = r && t.rooms.contains d.src && d.needs.all t.held.contains).map fun d => ⟨d.src,d.needs,some r,gained,false⟩
        | none => match (m.finds.find? fun x => t.rooms.contains x.place && gained.contains x.grants && decide (Allowed x.needs x.without t.held)) with
          | some x => some ⟨x.place,x.needs,none,gained,true⟩
          | none => (m.doors.find? fun d => t.rooms.contains d.src && d.needs.all t.held.contains && d.sets.any gained.contains).map fun d => ⟨d.src,d.needs,none,gained,false⟩
      record hard n u (log ++ event.toList)

/-- Keep the steps that the goal needs. Read them from the end. -/
private def slice (facts : List F) (rooms : List P) (log : List (Event P F)) : List (Event P F) :=
  (log.foldr (init := (facts,rooms,([] : List (Event P F)))) fun e (facts,rooms,out) =>
    if e.facts.any facts.contains || e.room.any rooms.contains then (e.needs ++ facts,e.src :: rooms,e :: out) else (facts,rooms,out)).2.2

section Search
variable [Hashable P] [Hashable F]

private def candidate (s : Spot P F) (goal : Goal P F) : Option (P × Option F) := do
  let hard := m.choices
  let .found route := (m.tours s.place s.held).findRoute hard hard.length goal.tour | none
  let steps := m.doors.length + m.facts.length + 1
  let first := record m hard steps ⟨[s.place],m.gain s.held []⟩ []
  let (last,log) := route.foldl (init := first) fun (t,log) f =>
    match m.finds.find? fun x => x.grants = f && t.rooms.contains x.place && decide (Allowed x.needs x.without t.held) with
    | some x => record m hard steps ⟨t.rooms,m.gain t.held [f]⟩ (log ++ [⟨x.place,x.needs,none,[f],true⟩])
    | none => (t,log)
  let facts ← goal.facts.find? fun l => l.all last.held.contains
  let place := if goal.places.isEmpty then [] else (last.rooms.filter goal.places.contains).take 1
  let useful := slice facts place log
  match useful.find? (·.find) with
  | some e => return (e.src,e.facts.head?)
  | none => return (← place.head?,none)

/-- The next useful step of a player at `s`, or `none`. The map must fit `roams`. The function follows one short plan for the goal, takes away the steps that
the plan does not need and gives the first find that is left. It then checks the step: the moves succeed, the fact is new and
the goal is still in reach. So a player who follows the hints never goes in circles. `none` means that the goal is
reached or out of reach, or that no step passes the check. Look at `unguided` before you rely on hints. -/
def hint? (s : Spot P F) (goal : Goal P F) : Option (Hint P F) := do
  if goal.met s then none
  let (place,fact) ← candidate m s goal
  let walk := m.actions.filter fun a => !(a matches .take _)
  let .found path := (m.system s.place s.held).findRoute walk m.places.length fun t => t.place = place | none
  let h : Hint P F := ⟨path ++ (fact.map Act.take).toList,place,fact⟩
  let after ← ({m.system s.place s.held with initial := s} : System _ _ Empty).replay h.path
  if h.fact.all (fun f => after.state.held.contains f && !s.held.contains f) && m.reaches? after.state.place goal after.state.held = some true then some h else none

/-- Positions between two choices from which the goal is in reach, but no hint exists. `none` means that the map does not fit `roams`. The
player stands in the first open room there, with all free facts. The list covers no position in which a free fact is still missing. -/
def unguided (start : P) (goal : Goal P F) (held : List F := []) : Option (List (Tour P F)) :=
  if !m.roams then none else
  some <| (((m.tours start held).explore m.choices m.choices.length).paths.toList.map (·.1)).filter fun t =>
    !goal.tour t && match t.rooms.head? with
      | some p => m.reaches? p goal t.held = some true && (m.hint? ⟨p,t.held⟩ goal).isNone
      | none => true

/-- The step of a hint is open now. It gives the named fact, which is new, and the goal stays in reach. -/
theorem hint_sound {s : Spot P F} {goal : Goal P F} {h : Hint P F} (hit : m.hint? s goal = some h) :
    ∃ t, (m.system s.place s.held).ReachableFrom s t ∧ (∀ f, h.fact = some f → f ∈ t.held ∧ f ∉ s.held) ∧
      ∃ u, (m.system t.place t.held).Reachable u ∧ goal.met u = true := by
  unfold hint? at hit
  split at hit
  · cases hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨c,_,hit⟩ := hit
    split at hit
    · obtain ⟨after,run,hit⟩ := Option.bind_eq_some_iff.mp hit
      split at hit
      · rename_i ok
        cases hit
        simp only [Bool.and_eq_true,decide_eq_true_eq,Option.all_eq_true,List.contains_eq_mem,Bool.not_eq_true',decide_eq_false_iff_not] at ok
        exact ⟨after.state,(System.reachable_iff_replay _ _).mpr ⟨_,after.signals,run⟩,ok.1,reaches_true ok.2⟩
      · cases hit
    · cases hit

end Search
end Gamelib.AreaMap
