import Gamelib.World.Rules.PeopleBase

/-! The words of a talk: beliefs as facts, and the short acts that a speaker can put before the free text. These are tools and no rule. -/

namespace Gamelib.World.Rules.People

/-- What somebody knows for sure, or else believes. -/
def knows? (t : Thing) (key : String) : Option String := (t.fact? s!"knows:{key}").filter (· != "")
def believes? (t : Thing) (key : String) : Option String := (knows? t key).orElse fun _ => (t.fact? s!"hears:{key}").filter (· != "")

/-- From where somebody has a belief, by the fact `from:KEY`: `saw`, or the number of the one who told it. Without the fact it is `own`. -/
def source? (t : Thing) (key : String) : Option String := if (believes? t key).isSome then some (((t.fact? s!"from:{key}").filter (· != "")).getD "own") else none

/-- An act of talk.
* `claim` states a value, and `guess` states it without knowledge. A claim against the own knowledge is a lie.
* `reveal` shows a proof, the good `proof:KEY`. Then the listener knows it. Only a reveal can correct an own claim.
* `deed` is an order that belongs to the talk, such as `do offer 1 rope for 2 coin` or `do consent peace`. Then the words and the deal come together. Another rule carries it out.
* `ask` wants to know something, and `warm` shows a feeling from -100 to 100, which changes the listener. `feel` is the change of the own feeling for the listener. -/
inductive Act where
  | claim (key value : String)
  | guess (key value : String)
  | reveal (key value : String)
  | ask (key : String)
  | warm (amount : Int)
  | deed (verb what : String)
  | feel (amount : Int)
  deriving Repr, BEq, Inhabited

/-- Read `claim thief=c`, `ask thief` or `warm -5`. -/
def Act.read? (s : String) : Option Act :=
  let s := s.trimAscii.toString
  let pair (make : String → String → Act) (rest : List String) : Option Act := match (" ".intercalate rest).splitOn "=" with
    | [k,v] => if k == "" || v == "" then none else some (make k v)
    | _ => none
  match s.splitOn " " with
  | "claim" :: r => pair .claim r
  | "guess" :: r => pair .guess r
  | "reveal" :: r => pair .reveal r
  | ["ask",k] => some (.ask k)
  | ["warm",n] => n.toInt?.map .warm
  | ["feel",n] => n.toInt?.map .feel
  | "do" :: v :: r => if v == "" || v == "say" then none else some (.deed v (" ".intercalate r))
  | _ => none

/-- Words are acts, separated by `;`, and after `|` the free text: `claim thief=c; warm 5 | It was C!` Acts that cannot be read make the whole words wrong. -/
def words? (s : String) : Option (List Act × String) :=
  let (l,text) := match s.splitOn "|" with | l :: r :: more => (l,"|".intercalate (r :: more)) | _ => if (Act.read? ((s.splitOn ";").headD "")).isSome then (s,"") else ("",s)
  (((l.splitOn ";").map (·.trimAscii.toString)).filter (· != "")).mapM Act.read? |>.map (·,text.trimAscii.toString)

end Gamelib.World.Rules.People
