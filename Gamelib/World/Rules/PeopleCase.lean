import Gamelib.World.Rules.PeopleBase

/-! Evidence: where people were, statements that cannot both be true, and suspicion.

The fact `stays` of a person lists places with a time, such as `hall 0 40;yard 52 90` in seconds. A statement about a stay is the value of a key such as `at:c:60` (where was `c` at second 60). All
functions here are exact about the
data and know nothing else. They see no motive. -/

namespace Gamelib.World.Rules.People

/-- Somebody was at a place from one second to another. -/
structure Stay where
  place : String
  from_ : Nat
  to : Nat
  deriving Repr, BEq, Inhabited, DecidableEq

def Stay.text (s : Stay) : String := s!"{s.place} {s.from_} {s.to}"
def Stay.read? (s : String) : Option Stay := match s.splitOn " " with
  | [p,a,b] => do some ⟨p,← a.toNat?,← b.toNat?⟩
  | _ => none
def staysOf (t : Thing) : List Stay := (((t.fact? "stays").getD "").splitOn ";").filterMap Stay.read?

/-- Two stays of one person cannot both be true: they are at different places, and the time between them is shorter than the way. -/
def Stay.clash (way : String → String → Nat) (a b : Stay) : Bool := a.place != b.place && a.from_ < b.to + way a.place b.place && b.from_ < a.to + way a.place b.place
/-- The order of two stays does not matter if the ways are equal in both directions. -/
theorem Stay.clash_comm (way : String → String → Nat) (h : ∀ x y, way x y = way y x) (a b : Stay) : a.clash way b = b.clash way a := by
  simp only [Stay.clash,h b.place a.place,bne_comm (a := b.place)]
  cases a.place != b.place <;> cases decide (a.from_ < b.to + way a.place b.place) <;> simp
/-- All pairs of stays that cannot both be true. -/
def clashes (way : String → String → Nat) : List Stay → List (Stay × Stay)
  | [] => []
  | a :: l => (l.filter (a.clash way ·)).map (a,·) ++ clashes way l
/-- Somebody with these stays can have been at a place at a time: no stay makes it impossible. Nobody has an alibi without stays. -/
def chance (way : String → String → Nat) (l : List Stay) (place : String) (at_ : Nat) : Bool := !l.any fun s => s.clash way ⟨place,at_,at_+1⟩

/-- Each thing with legs writes its stays at the places that have the stat `chamber`, a radius in meters, into its own fact `stays`. A look comes each `every` seconds, so a shorter visit can be
missed. Only the last `keep` stays remain. -/
def stays (every : Float := 1) (keep : Nat := 40) : Rule Unit := .of "stays" fun w => if !due w every then #[] else
  let now := w.time.floor.toUInt64.toNat
  let places := w.things.filterMap fun t => let r := t.base "chamber"; if t.gone || r ≤ 0 then none else some (t.name,t.at_,r)
  let step := every.ceil.toUInt64.toNat + 1
  w.things.zipIdx.filterMap fun (t,i) => if t.gone || t.legs ≤ 0 then none else
    (places.find? fun (_,p,r) => (p - t.at_).length ≤ r).map fun (n,_,_) =>
      let l := staysOf t
      let l : List Stay := match l.getLast? with
        | some s => if s.place == n && now ≤ s.to + step then l.dropLast ++ [{s with to := now}] else l ++ [Stay.mk n now now]
        | none => [Stay.mk n now now]
      .learn i "stays" (";".intercalate ((l.drop (l.length - keep)).map Stay.text))

/-- Statements about the same key that differ, or that the caller calls a contradiction. `against` gets two keys with their values. -/
structure Logic where
  against : (String × String) → (String × String) → Bool := fun a b => a.1 == b.1 && a.2 != b.2
  axis : String := "suspect"
  amount : Float := 20

/-- Two statements about stays, with keys such as `at:c:60`, that cannot both be true because of the way. -/
def Logic.ways (way : String → String → Nat) (a b : String × String) : Bool := match a.1.splitOn ":",b.1.splitOn ":" with
  | ["at",x,s],["at",y,t] => x == y && match s.toNat?,t.toNat? with | some s,some t => Stay.clash way ⟨a.2,s,s+1⟩ ⟨b.2,t,t+1⟩ | _,_ => false
  | _,_ => a.1 == b.1 && a.2 != b.2

/-- When somebody hears a claim that contradicts something it knows or something that the same speaker said to all before, its tie `axis` to the speaker rises by `amount`. An event `clash` names
both statements. A mistake looks the same as a lie. -/
def doubts (l : Logic := {}) : Rule Unit := .of "doubts" fun w => w.events.flatMap fun e => Id.run do
  if e.kind != "told" then return #[]
  let (some i,some j) := (e.who,e.whom) | return #[]
  let (some t,some u) := (w.thing? i,w.thing? j) | return #[]
  let [k,v] := e.what.splitOn "=" | return #[]
  let known (t : Thing) (start : String) := t.facts.filterMap fun (a,b) => if b != "" && a.startsWith start then some ((a.drop start.length).toString,b) else none
  match ((known u "knows:") ++ known t "said:").find? fun x => x != (k,v) && l.against x (k,v) with
  | some (a,b) => return #[.tie j i l.axis l.amount,.event {kind := "clash",who := some j,whom := some i,what := s!"{k}={v} / {a}={b}"}]
  | none => return #[]

end Gamelib.World.Rules.People
