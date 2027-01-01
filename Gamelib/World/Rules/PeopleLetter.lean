import Lean.Data.Json
import Gamelib.World.Rules.PeopleWords

/-! Words for a program that asks a language model: what one speaker knows as JSON, the shape of an answer, and the way from an answer to an order. This module asks nobody, and it is no rule.

The model never changes the world. Its answer becomes the same order `say` or `vote` that a person gives, and the rules then accept or refuse it. A view holds nothing that the speaker cannot know:
its own facts, goods and ties, and the names of those in reach. Names that are the same make a view unclear, so give different ones. -/

namespace Gamelib.World.Rules.People
open Lean (Json toJson)

namespace Letter

private def text := Json.mkObj [("type","string")]
private def number := Json.mkObj [("type","integer")]
private def choice (l : List String) := if l.isEmpty then text else Json.mkObj [("type","string"),("enum",toJson l)]
private def record (fields : List (String × Json)) : Json :=
  Json.mkObj [("type","object"),("properties",Json.mkObj fields),("required",toJson (fields.map (·.1))),("additionalProperties",false)]
private def list (item : Json) := Json.mkObj [("type","array"),("items",item)]
private def whole (x : Float) : Json := toJson x.round.toInt64.toInt

/-- Those who hear somebody within `reach` meters, or the members of its groups if it has no body. -/
def hearers (w : World) (i : Id) (reach : Float := 8) : List Id := match w.thing? i with
  | none => []
  | some t => if t.parts.isEmpty then (t.ties.flatMap fun (g,a,x) => if a == "member" && 0 < x then ((members w g).toList.map (·.1)).filter (· != i) else []).eraseDups
    else ((w.near t.at_ reach fun j u => j != i && !u.gone && (0 < u.legs || !u.facts.isEmpty)).map (·.1)).toList

/-- What a speaker can know: the time, itself, those near with its own feelings for them, its beliefs with their sources, and what it has said. Keys that begin with an entry of `hide` are left out.
`log` lists the last words as the caller kept them. -/
def view (w : World) (i : Id) (reach : Float := 8) (hide : List String := []) (log : List String := []) : Json := match w.thing? i with
  | none => .null
  | some t =>
    let keys := (t.facts.filterMap fun (k,v) => if v != "" && (k.startsWith "knows:" || k.startsWith "hears:") then some (k.drop 6).toString else none).eraseDups.filter fun k =>
      !hide.any (k.startsWith ·)
    let from_ (k : String) := let s := (source? t k).getD "own"; match s.toNat? with | some j => named w j | none => s
    Json.mkObj [("time",whole w.time),("name",Json.str t.name),("side",Json.str t.side),
      ("facts",Json.mkObj ((t.facts.filter fun (k,v) => v != "" && !["knows:","hears:","said:","from:"].any (k.startsWith ·) && !hide.any (k.startsWith ·)).map fun (k,v) => (k,Json.str v))),
      ("goods",Json.mkObj (t.goods.map fun (k,n) => (k,toJson n))),
      ("near",toJson ((hearers w i reach).map fun j => Json.mkObj [("name",Json.str (named w j)),("liking",whole (t.tie j "liking"))])),
      ("knows",toJson (keys.map fun k => Json.mkObj [("topic",Json.str k),("value",toJson ((believes? t k).getD "")),("sure",toJson (knows? t k).isSome),("source",toJson (from_ k))])),
      ("said",Json.mkObj (t.facts.filterMap fun (k,v) => if k.startsWith "said:" then some ((k.drop 5).toString,Json.str v) else none)),
      ("log",toJson log)]

/-- The shape of an answer: to whom, the words, and the acts. `topic` of a `do` is the verb. -/
def schema (names : List String := []) (kinds : List String := ["claim","guess","reveal","ask","warm","feel","do"]) : Json := record [("to",choice (if names.isEmpty then [] else "" :: names)),
  ("words",text),
  ("acts",list (record [("kind",choice kinds),("topic",text),("value",text)]))]
/-- The shape of a vote. -/
def ballot (choices : List String) : Json := record [("vote",choice choices)]

private def field (j : Json) (k : String) : Except String String := j.getObjValAs? String k
/-- Somebody with this name among those who hear. -/
private def called (w : World) (l : List Id) (name : String) : Except String Id := match l.filter (named w · == name) with
  | [j] => .ok j
  | [] => .error s!"nobody near has the name {name}"
  | _ => .error s!"two have the name {name}"

/-- One act as the text of the order `say`. Marks that divide acts are errors, so no value can carry a second act. -/
def act (kind topic value : String) : Except String String :=
  if [topic,value].any fun s => s.any fun c => c == ';' || c == '|' || c == '\n' then .error "a mark that divides acts" else
  let s := if ["claim","guess","reveal"].contains kind then s!"{kind} {topic}={value}" else if kind == "ask" then s!"ask {topic}"
    else if kind == "warm" || kind == "feel" then s!"{kind} {value}" else if kind == "do" then s!"do {topic} {value}" else ""
  match Act.read? s with | some _ => .ok s | none => .error s!"no act: {kind} {topic} {value}"

/-- An answer as an order of the speaker `i`, or what is wrong with it. An empty `to` speaks to all near. A feeling of zero is no act. -/
def read (w : World) (i : Id) (j : Json) (reach : Float := 8) : Except String Order := do
  let to ← field j "to"
  let words ← field j "words"
  let target ← if to == "" then pure none else some <$> called w (hearers w i reach) to
  let acts ← (← (← j.getObjVal? "acts").getArr?).toList.mapM fun a => return (← field a "kind",← field a "topic",← field a "value")
  let acts ← (acts.filter fun (k,_,v) => !((k == "warm" || k == "feel") && v == "0")).mapM fun (k,t,v) => act k t v
  return {who := i,verb := "say",target,what := s!"{"; ".intercalate acts} | {words}"}

/-- A vote as an order. A choice is the name of a member of `group`, or else one of the `words`. An empty choice passes. -/
def readVote (w : World) (i group : Id) (j : Json) (words : List String := []) : Except String Order := do
  let v ← field j "vote"
  if v == "" || words.contains v then return {who := i,verb := "vote",what := v}
  return {who := i,verb := "vote",target := some (← called w ((members w group).toList.map (·.1)) v)}

/-- People from a file, for a talk without a land: a list of objects with `name`, and if wanted `side`, `facts`, `goods` and `liking`, which names others of the list. -/
def people (j : Json) : Except String (Array Thing) := do
  let all ← j.getArr?
  let names ← all.mapM (field · "name")
  let pairs (x : Json) (k : String) : Except String (List (String × Json)) := match x.getObjVal? k with
    | .ok v => do return (← v.getObj?).toList
    | .error _ => .ok []
  if names.toList.eraseDups.length != names.size then throw "two have the same name"
  all.mapIdxM fun i x => do
    let known := ["name","side","facts","goods","liking"]
    if let some (k,_) := (← x.getObj?).toList.find? fun (k,_) => !known.contains k then throw s!"unknown field {k}"
    let facts ← (← pairs x "facts").mapM fun (k,v) => return (k,← v.getStr?)
    let goods ← (← pairs x "goods").mapM fun (k,v) => return (k,← v.getNat?)
    let ties ← (← pairs x "liking").mapM fun (k,v) => do match names.idxOf? k with
      | some n => return (n,"liking",Float.ofInt (← v.getInt?))
      | none => throw s!"nobody has the name {k}"
    return {name := names.getD i "",side := ((field x "side").toOption).getD "",facts,goods,ties}

end Letter
end Gamelib.World.Rules.People
