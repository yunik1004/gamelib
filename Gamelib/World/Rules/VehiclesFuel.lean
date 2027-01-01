import Gamelib.World.Rule

/-! A map of places for trips by ship, by aircraft or through space, with the cost of each way, tanks and pumps. It finds places from which a ship cannot come back.

Costs, tanks and fuel are whole numbers in one unit, for example m/s or kilograms. A pump fills the tank. `FuelChart.best` gives the most fuel with which a ship can stand at each place, and
`best_sound` proves that a way leads there with this fuel. `FuelChart.stranded` lists the places that a ship can reach but not leave, and `FuelChart.lasts` lists the single steps after which there
is no way back. Show a warning before such a step.

Limits: the cost of a way does not depend on the day, and the same tank holds for all loads. Use one chart for each ship and load, with the dearest day that the game allows. Time and money do not
count. `best` proves ways that it finds. No theorem says that it finds all of them, but it repeats its rounds until nothing changes. -/

namespace Gamelib.World.Rules.Vehicles

/-- One way between two places. -/
structure FuelLeg where
  from_ : Nat
  to : Nat
  cost : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The ways between the places `0` to `places-1`. -/
structure FuelChart where
  places : Nat
  legs : List FuelLeg
  pumps : List Nat
  tank : Nat
  deriving Repr, Inhabited

namespace FuelChart
variable (c : FuelChart)

/-- The fuel after an arrival. -/
def arrive (place fuel : Nat) : Nat := if c.pumps.contains place then max fuel c.tank else fuel

/-- A ship that starts at a place with some fuel can stand at another place with some fuel. -/
inductive Way (start fuel : Nat) : Nat → Nat → Prop where
  | stay : Way start fuel start (c.arrive start fuel)
  | go {p f : Nat} (before : Way start fuel p f) (l : FuelLeg) (known : l ∈ c.legs) (here : l.from_ = p) (enough : l.cost ≤ f) :
      Way start fuel l.to (c.arrive l.to (f-l.cost))

/-- Keep the greater fuel for a place. -/
private def put (p f : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(p,f)]
  | (q,g) :: l => if q = p then (p,max f g) :: l else (q,g) :: put p f l
/-- One round: each leg from each known place. -/
private def round (t : List (Nat × Nat)) : List (Nat × Nat) :=
  (t.flatMap fun (p,f) => c.legs.filterMap fun l => if l.from_ = p ∧ l.cost ≤ f then some (l.to,c.arrive l.to (f-l.cost)) else none).foldl (fun t x => put x.1 x.2 t) t
private def rounds : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0,t => t
  | n+1,t => if c.round t = t then t else rounds n (c.round t)
/-- The places that a ship can reach, each one with the most fuel. -/
def best (start fuel : Nat) : List (Nat × Nat) := c.rounds ((c.places+1)*(c.pumps.length+2)) [(start,c.arrive start fuel)]

private theorem put_mem {p f : Nat} {x : Nat × Nat} {t : List (Nat × Nat)} (h : x ∈ put p f t) : x = (p,f) ∨ x ∈ t := by
  induction t with
  | nil => simpa [put] using h
  | cons y l ih =>
    obtain ⟨q,g⟩ := y
    unfold put at h
    split at h
    · rename_i same
      rcases List.mem_cons.mp h with h | h
      · rcases Nat.le_total f g with le | le
        · right; rw [h,Nat.max_eq_right le,same]; exact List.mem_cons_self
        · left; rw [h,Nat.max_eq_left le]
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact .inr (h ▸ List.mem_cons_self)
      · exact (ih h).imp id (List.mem_cons_of_mem _)
private theorem fold_mem {x : Nat × Nat} : ∀ {l t : List (Nat × Nat)}, x ∈ l.foldl (fun t x => put x.1 x.2 t) t → x ∈ l ∨ x ∈ t
  | [],_,h => .inr h
  | y :: l,t,h => by
    rcases fold_mem (l := l) h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases put_mem h with h | h
      · exact .inl (h ▸ List.mem_cons_self)
      · exact .inr h

private theorem round_sound {start fuel : Nat} {t : List (Nat × Nat)} (h : ∀ x ∈ t, c.Way start fuel x.1 x.2) : ∀ x ∈ c.round t, c.Way start fuel x.1 x.2 := by
  intro x at_
  rcases fold_mem at_ with new | old
  · obtain ⟨y,known,step⟩ := List.mem_flatMap.mp new
    obtain ⟨l,leg,eq⟩ := List.mem_filterMap.mp step
    split at eq
    · rename_i ok
      cases eq
      exact .go (h y known) l leg ok.1 ok.2
    · cases eq
  · exact h x old
private theorem rounds_sound {start fuel : Nat} : ∀ (n : Nat) {t : List (Nat × Nat)}, (∀ x ∈ t, c.Way start fuel x.1 x.2) → ∀ x ∈ c.rounds n t, c.Way start fuel x.1 x.2
  | 0,_,h => h
  | n+1,t,h => by
    unfold rounds
    split
    · exact h
    · exact rounds_sound n (c.round_sound h)
/-- A way leads to each place of the answer with the named fuel. -/
theorem best_sound {start fuel p f : Nat} (h : (p,f) ∈ c.best start fuel) : c.Way start fuel p f := by
  refine c.rounds_sound _ ?_ (p,f) h
  intro x one
  rw [List.mem_singleton.mp one]
  exact .stay

/-- The most fuel at a place. -/
def left? (start fuel place : Nat) : Option Nat := ((c.best start fuel).find? (·.1 = place)).map (·.2)
/-- From this place and with this fuel, a way leads to a pump. -/
def safe (place fuel : Nat) : Bool := (c.best place fuel).any fun (p,_) => c.pumps.contains p
/-- A safe ship has a way to a pump. -/
theorem safe_sound {place fuel : Nat} (h : c.safe place fuel = true) : ∃ p f, p ∈ c.pumps ∧ c.Way place fuel p f := by
  obtain ⟨⟨p,f⟩,at_,pump⟩ := List.any_eq_true.mp h
  exact ⟨p,f,by simpa using pump,c.best_sound at_⟩

/-- Places that a ship with a full tank reaches from `start`, but that it cannot leave for a pump even with the most fuel. -/
def stranded (start : Nat) : List Nat := ((c.best start c.tank).filter fun (p,f) => !c.safe p f).map (·.1)
/-- Places that no ship with a full tank reaches from `start`. -/
def unreached (start : Nat) : List Nat := let l := c.best start c.tank; (List.range c.places).filter fun p => !l.any (·.1 = p)
/-- Steps from a safe state with the most fuel that the tank allows, after which no way leads to a pump. -/
def lasts (start : Nat) : List FuelLeg := (c.best start c.tank).flatMap fun (p,f) => if !c.safe p f then []
    else c.legs.filter fun l => l.from_ = p && l.cost ≤ f && !c.safe l.to (c.arrive l.to (f-l.cost))
/-- The smallest tank up to `most` with which no place strands a ship and each place is reached. -/
def needs (start most : Nat) (step : Nat := 1) : Option Nat := ((List.range (most/max 1 step+1)).map (·*max 1 step)).find? fun t => let d := {c with tank := t}; (d.stranded start).isEmpty &&
    (d.unreached start).isEmpty
/-- Mistakes in the data. -/
def faults : List String :=
  (if c.pumps.isEmpty then ["no pump"] else []) ++
  (c.pumps.filter (c.places ≤ ·)).map (s!"pump {·} has no place") ++
  (c.legs.filter fun l => c.places ≤ l.from_ || c.places ≤ l.to || l.from_ = l.to).map fun l => s!"leg {l.from_} to {l.to} has no place"
end FuelChart

end Gamelib.World.Rules.Vehicles
