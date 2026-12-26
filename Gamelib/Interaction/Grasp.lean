/-! Which finger does which action, and which actions a player must do at the same time. Use it for a gamepad, a keyboard or a touch screen.

Limits: the check knows only the list of moments that you write. It does not know how far a finger can reach or how fast it moves. A person must try the controls. -/

namespace Gamelib

/-- One action with its button and the finger on it. -/
structure Grasp.Key (A : Type) where
  act : A
  button : String
  finger : String
  deriving Repr, BEq, Inhabited

/-- One set of controls. An action without a key happens without the player, for example automatic gas. -/
structure Grasp (A : Type) where
  name : String
  keys : List (Grasp.Key A)
  deriving Repr, Inhabited

namespace Grasp
variable {A : Type} [BEq A] (g : Grasp A)

def key? (a : A) : Option (Key A) := g.keys.find? (·.act == a)
/-- Actions without a key. The caller decides which of them the game does alone. -/
def missing (l : List A) : List A := l.filter fun a => (g.key? a).isNone

/-- Two different actions of one moment that need the same button or the same finger. -/
def clashes (moment : List A) : List (A × A) :=
  let rec go : List A → List (A × A)
    | [] => []
    | a :: rest => (rest.filterMap fun b => match g.key? a,g.key? b with
        | some x,some y => if a != b && (x.button == y.button || x.finger == y.finger) then some (a,b) else none
        | _,_ => none) ++ go rest
  go moment

/-- The moments that these controls do not allow, with the actions that disturb each other. -/
def faults (moments : List (List A)) : List (List A × List (A × A)) := moments.filterMap fun m => match g.clashes m with | [] => none | l => some (m,l)
/-- The different fingers. Use it for controls for one hand. -/
def fingers : List String := (g.keys.map (·.finger)).eraseDups

/-- Without a clash, two actions next to each other in a moment have different buttons and different fingers. -/
theorem clashes_nil {a b : A} {l : List A} {x y : Key A} (h : g.clashes (a :: l) = []) (hb : b ∈ l) (hx : g.key? a = some x) (hy : g.key? b = some y) (ne : (a != b) = true) :
    x.button ≠ y.button ∧ x.finger ≠ y.finger := by
  simp only [clashes,clashes.go,List.append_eq_nil_iff,List.filterMap_eq_nil_iff] at h
  have k := h.1 b hb
  simp only [hx,hy,ne,Bool.true_and] at k
  constructor <;> intro e <;> simp [e] at k

end Grasp
end Gamelib
