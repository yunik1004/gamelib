import Gamelib.Space.Rect
import Gamelib.Verification.Balance.Lab

/-! Random maps with fair resources: ore patches, trees, wells or shops on a map from a seed. Each rule guarantees a number of finds in a band around the start, so that no seed leaves the player without starter resources.
A generated map is checked again, and a map that breaks a rule is never returned. -/

namespace Gamelib

/-- One find on the map: a rectangle of ground with an amount in it. -/
structure Deposit (K : Type) where
  kind : K
  area : Rect
  amount : Nat := 1
  deriving Repr, DecidableEq

namespace Deposit
variable {K : Type}
/-- The steps along both axes from a place to the middle of the find. -/
def steps (home : Nat × Nat) (d : Deposit K) : Nat := let c := d.area.center; ((c.1 : Int)-home.1).natAbs+((c.2 : Int)-home.2).natAbs

/-- At least `count` finds of a kind lie `near` to `far` steps from the start. `amount` gives the content for a distance, so that far finds can be richer. -/
structure Rule (K : Type) where
  kind : K
  count : Nat := 1
  near : Nat := 0
  far : Nat
  width : Nat := 1
  height : Nat := 1
  amount : Nat → Nat := fun _ => 1

/-- A map of `width` to `height` cells with a start. `gap` cells stay free between two finds, and `clear` steps around the start hold none. -/
structure Land (K : Type) where
  width : Nat
  height : Nat
  home : Nat × Nat
  gap : Nat := 0
  clear : Nat := 0
  rules : List (Rule K)

inductive Issue where
  /-- The rule at this position has only `found` finds. -/
  | short (rule found : Nat)
  /-- Two finds, by their position in the list, overlap or are closer than the gap. -/
  | close (a b : Nat)
  | outside (find : Nat)
  /-- The find lies at the start or has nothing in it. -/
  | bad (find : Nat)
  deriving Repr, DecidableEq

namespace Land
variable (m : Land K)
/-- Two finds with less than `gap` free cells between them. -/
def tight (a b : Rect) : Bool := (⟨a.x,a.y,a.width+m.gap,a.height+m.gap⟩ : Rect).overlaps ⟨b.x,b.y,b.width+m.gap,b.height+m.gap⟩
def fits (d : Deposit K) : Bool := d.area.x+d.area.width ≤ m.width && d.area.y+d.area.height ≤ m.height
variable [BEq K]
def inBand (r : Rule K) (d : Deposit K) : Bool := d.kind == r.kind && r.near ≤ d.steps m.home && d.steps m.home ≤ r.far
/-- All broken rules of a map. It accepts maps from any source, such as one drawn by hand. -/
def issues (l : List (Deposit K)) : List Issue :=
  (m.rules.zipIdx.filterMap fun (r,i) => let n := l.countP (m.inBand r); if n < r.count then some (.short i n) else none) ++
  (l.zipIdx.flatMap fun (d,i) => (l.zipIdx.filter fun (e,j) => i < j && m.tight d.area e.area).map fun (_,j) => .close i j) ++
  l.zipIdx.flatMap fun (d,i) => (if m.fits d then [] else [.outside i]) ++ if m.clear ≤ d.steps m.home && d.amount != 0 then [] else [.bad i]
/-- Without a fault, each rule has its finds. -/
theorem issues_enough {l : List (Deposit K)} (h : m.issues l = []) {r : Rule K} (hr : r ∈ m.rules) : r.count ≤ l.countP (m.inBand r) := by
  simp only [issues,List.append_eq_nil_iff,List.filterMap_eq_nil_iff] at h
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hr
  have := h.1.1 (r,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  simpa using this

private def scatter (seed tries : Nat) : List (Deposit K) := Id.run do
  let mut dice := Lab.Dice.ofSeed seed
  let mut l : List (Deposit K) := []
  for r in m.rules do
    -- The corner lies in the square around the start that holds the band.
    let from_ (h size : Nat) : Nat := h-(r.far+size/2)
    let span (h size side : Nat) : Nat := min (h+r.far+1) (side+1-size)-from_ h size
    let (x,y) := (from_ m.home.1 r.width,from_ m.home.2 r.height)
    for _ in [:r.count] do
      for _ in [:tries] do
        let (a,d) := dice.roll (span m.home.1 r.width m.width); let (b,d) := d.roll (span m.home.2 r.height m.height)
        dice := d
        let area : Rect := ⟨x+a,y+b,r.width,r.height⟩
        let d : Deposit K := {kind := r.kind,area,amount := 1}
        if m.inBand r d && m.fits d && m.clear ≤ d.steps m.home && l.all fun e => !m.tight area e.area then
          l := {d with amount := r.amount (d.steps m.home)} :: l
          break
  return l.reverse
/-- Put the finds of all rules on the map, one rule after another. Each find tries up to `tries` random places in its band. Put the rules with the fewest places first. `none` means that this seed ran out of tries. It proves nothing about other seeds. -/
def make? (seed : Nat) (tries : Nat := 200) : Option (List (Deposit K)) := (some (m.scatter seed tries)).filter fun l => (m.issues l).isEmpty
/-- A generated map breaks no rule. So `issues_enough` gives the starter resources of each map that a player can see. -/
theorem make?_sound {seed tries : Nat} {l : List (Deposit K)} (h : m.make? seed tries = some l) : m.issues l = [] := by
  simpa using (Option.filter_eq_some_iff.mp h).2
/-- Try the seeds `seed`, `seed+1` and so on, and give the first map with its seed. Use it in the game, so that a seed without a map never reaches a player. -/
def first? (seed : Nat) (seeds : Nat := 20) (tries : Nat := 200) : Option (Nat × List (Deposit K)) := (List.range seeds).findSome? fun i => (m.make? (seed+i) tries).map (seed+i,·)
/-- The seeds of a range that give no map. -/
def failing (from_ count : Nat) (tries : Nat := 200) : List Nat := (List.range' from_ count).filter fun s => (m.make? s tries).isNone
end Land
end Deposit
end Gamelib
