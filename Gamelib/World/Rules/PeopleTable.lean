import Gamelib.World.Rules.PeopleLetter
import Gamelib.World.Rules.PeopleTalk
import Gamelib.World.Rules.PeopleVotes

/-! A table with secret roles as data that a file can hold: night, talk and vote, again and again, until a team wins. Any seat can be a computer player, a person, or a language model that another
program asks. The rules `roles`, `nights`, `talk`, `suspicions`, `voters` and `votes` do the work, and this file only says whose turn it is.

Limits: The free words change no mind: only the claims do. A game with missions, tasks or
cards in the middle needs its own list of rules. One game says nothing about the balance of the roles. -/

namespace Gamelib.World.Rules.People.Table
open Lean

/-- A role. `acts` are its powers in the night: `strike`, `guard`, `block`, `look`, `lookTeam` or `rob`. `sees` lists teams or roles whose members it knows, and `text` tells everybody what it can
do. -/
structure Part where
  name : String
  team : String
  text : String
  count : Nat := 1
  sees : List String := []
  acts : List String := []
  deriving Repr, DecidableEq, Inhabited, ToJson, FromJson
/-- When a team wins: nobody of the team `gone` is left, or without this name, the own team is at least as strong as all others together. -/
structure End where
  name : String
  team : String
  gone : String := ""
  deriving Repr, DecidableEq, Inhabited, ToJson, FromJson
/-- A whole game. `bad` lists the teams that others want to find. `reveal` shows the role of somebody who leaves. `limit` is the most days, and `rounds` the rounds of talk in a day. -/
structure Party where
  name : String
  rules : String
  parts : List Part
  bad : List String
  ends : List End
  reveal : Bool := true
  rounds : Nat := 1
  limit : Nat := 6
  words : Nat := 60
  letters : Nat := 450
  claims : Nat := 3
  deriving Repr, DecidableEq, Inhabited, ToJson, FromJson
/-- What the public has seen. `who` is the seat, and `kind` is `said`, `voted`, `left` or `day`. -/
structure Note where
  day : Nat
  kind : String
  who : Nat := 0
  text : String := ""
  deriving Repr, DecidableEq, Inhabited, ToJson, FromJson
structure Result where
  roles : List String := []
  won : Option String := none
  team : Option String := none
  days : Nat := 0
  alive : List Nat := []
  notes : List Note := []
  deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

/-- The name of a seat. Seats count from one. -/
def seat (i : Nat) : String := s!"seat {i}"

namespace Party
variable (p : Party)
def seats : Nat := p.parts.foldl (· + ·.count) 0
def part? (role : String) : Option Part := p.parts.find? (·.name == role)

/-- The public text of the game: the rules, and what each role can do. -/
def text : String := "\n".intercalate ([p.rules] ++ (p.parts.map fun r => s!"{r.name}, team {r.team}, {r.count} of {p.seats} seats: {r.text}") ++
  [s!"The game ends after {p.limit} days without a winner."])

private def deed? : String → Option (Deed × Nat)
  | "block" => some (.block,10) | "rob" => some (.rob,20) | "guard" => some (.guard,30) | "look" => some (.look false,40) | "lookTeam" => some (.look true,40) | "strike" => some (.strike 1000,
    50) | _ => none
/-- The powers of all roles. -/
def powers : List Power := p.parts.flatMap fun r => r.acts.filterMap fun a => (deed? a).map fun (deed,first) => {verb := s!"{a} {r.name}",role := r.name,deed,first}

/-- The table is the thing 0, and each seat is the thing with its number. -/
def start (seed : Nat) : World :=
  ({things := #[{name := "table"}] ++ (Array.range p.seats).map fun i => {name := seat (i+1),stats := [("voter",1),("lies",1)],ties := [(0,"member",1)],meters := [("health",⟨1,1,
    0⟩)]},tick := 1,seed} : World).ready

private def dark (w : World) : Bool := (w.thing? 0).any (·.fact? "phase" == some "night")
private def ballot : Motion := {name := "out",people := true,draw := .nobody}
/-- A rule without the orders that the seats in `own` give by themselves. All words go to the whole table. -/
private def mute (own : List Nat) (verbs : List String) (r : Rule α) : Rule α := .keep s!"mute {" ".intercalate verbs}" r.start fun w s =>
  let (l,s) := r.act w s
  ((l.toArray.flatMap (·.2)).filterMap fun
    | .order o => if verbs.contains o.verb && own.contains o.who then none else some (.order (if o.verb == "say" && o.target.isNone then {o with target := some 0} else o))
    | c => some c,s)
/-- All rules of a table. The seats in `own` speak, vote and use their powers by themselves, so the computer players give no such orders for them. -/
def laws (own : List Nat) :=
  roles (p.parts.map fun r => {name := r.name,team := r.team,count := r.count,sees := r.sees}) ++ mute own ("say" :: p.powers.map (·.verb)) (schemers p.powers dark p.bad "table") ++
    nights p.powers dark ++
  talk {length := 100000,acts := p.claims,apart := 0} ++ suspicions p.bad ++ mute own ["vote"] (voters "out" p.bad (wait := 1)) ++ votes [ballot]

/-- What one seat knows. The view of the rule `Letter` holds its role, its team and what it has learned, with seats as `role:NUMBER`, and the public notes. -/
def view (w : World) (notes : List Note) (i : Nat) : Json :=
  let alive := (List.range' 1 p.seats).filter fun j => (w.thing? j).isSome
  (Letter.view w i (log := notes.map fun n => s!"day {n.day}: {if n.kind == "day" then "" else seat n.who ++ " "}{if n.kind == "said" then "says: " else ""}{n.text}")).mergeObj
    (Json.mkObj [("me",toJson i),("alive",toJson (alive.map seat)),("roles",toJson (p.parts.map (·.name))),
      ("limits",Json.mkObj [("words",toJson p.words),("letters",toJson p.letters),("claims",toJson p.claims)])])
def speechSchema : Json := Letter.schema [] ["claim","ask"]
def voteSchema (options : List Nat) : Json := Letter.ballot ("" :: options.map seat)
/-- The shape of an answer in the night: the seat on which the power works, or an empty text for nobody. -/
def nightSchema (options : List Nat) : Json := Json.mkObj [("type","object"),("properties",Json.mkObj [("target",Json.mkObj [("type","string"),("enum",toJson ("" :: options.map seat))])]),
  ("required",toJson ["target"]),("additionalProperties",false)]
/-- What a power does, in words for a speaker. -/
def powerText : String → String
  | "strike" => "takes the seat out of the game, and seats with the same power choose one target by most votes" | "guard" => "saves the seat from a strike in this night"
  | "block" => "stops the power of the seat in this night" | "look" => "shows you the role of the seat" | "lookTeam" => "shows you the team of the seat"
  | "rob" => "changes your role for the role of the seat" | _ => ""

private def counted (t : String) : Nat := ((tidy t).splitOn " ").countP (!·.isEmpty)
/-- The order of a speech, or why it breaks the rules. -/
def readSpeech (w : World) (i : Nat) (j : Json) : Except String Order := do
  let o ← Letter.read w i j
  let some (acts,text) := words? o.what | throw "the claims cannot be read"
  if counted text == 0 then throw "the speech has no words"
  if p.words < counted text || p.letters < text.length then throw s!"the speech is longer than {p.words} words or {p.letters} letters"
  if p.claims < acts.length then throw s!"more than {p.claims} claims"
  for a in acts do
    if let .claim k v := a then
      let ok := match k.splitOn ":" with
        | [what,n] => (n.toNat?.any fun n => 1 ≤ n && n ≤ p.seats) && (if what == "role" then p.parts.any (·.name == v) else what == "team" && p.parts.any (·.team == v))
        | _ => false
      if !ok then throw s!"the claim '{k}={v}' needs team:NUMBER or role:NUMBER and a team or a role of this game"
  return {o with target := some 0}

/-- The seat `j` leaves. If all see its role, they remember who has told a lie about it, and trust the ones who were right a little more. -/
private def leave (w : World) (j : Id) : World := Id.run do
  let mut out := #[.remove j]
  if p.reveal then if let some t := w.thing? j then
    let (role,team) := ((t.fact? "role").getD "",(t.fact? "team").getD "")
    for (i,_) in members w 0 do if i != j then
      out := out ++ #[.learn i s!"knows:role:{j}" role,.learn i s!"knows:team:{j}" team]
      for (k,_) in members w 0 do if k != i && k != j then
        for (what,v) in [("role",role),("team",team)] do
          if let some x := (w.thing? k).bind (·.fact? s!"said:{what}:{j}") then out := out.push (.tie i k "suspect" (if x == v then -5 else 15))
  return w.apply out

/-- The free words first, and then the claims and the other acts. -/
private def spoken (what : String) : String := match words? what with
  | some (acts,text) => " ".intercalate ((if text == "" then [] else [text]) ++ if acts.isEmpty then [] else [s!"[{((what.splitOn "|").headD "").trimAscii}]"])
  | none => what

/-- The first end that holds. -/
def end? (w : World) : Option End :=
  let team (t : String) : Nat := w.things.foldl (fun n x => if !x.gone && x.fact? "team" == some t then n+1 else n) 0
  let all := w.things.foldl (fun n x => if !x.gone && (x.fact? "team").isSome then n+1 else n) 0
  p.ends.find? fun e => if e.gone != "" then team e.gone == 0 else all ≤ 2*team e.team

/-- Play a game. `speak` and `choose` get a seat of `own`, its view and the reasons of the last refusal. `act` also gets a power of the seat, such as `strike`, and asks for its target in the night.
Without an answer the game stops, and its result has no winner. -/
@[specialize] def play {m : Type → Type} [Monad m] (own : List Nat) (speak : Nat → Json → List String → m (Option Json)) (choose : Nat → Json → List Nat → List String → m (Option Json))
    (act : Nat → Json → String → List Nat → List String → m (Option Json))
    (seed : Nat) (tries : Nat := 2) : m Result := do
  let r := p.laws own
  let mut w := p.start seed
  let mut s := r.start w
  let mut out : Result := {}
  let mut met : Nat := 0
  (w,s) := step r {w with orders := #[{who := 0,verb := "cast",target := some 0}]} s
  let role (w : World) (i : Nat) : String := ((w.things[i]?).bind (·.fact? "role")).getD ""
  out := {out with roles := (List.range' 1 p.seats).map (role w)}
  for day in [1:p.limit+1] do
    out := {out with days := day,notes := out.notes ++ [{day,kind := "day",text := "begins"}]}
    -- The night: the powers are chosen in the dark and happen at its end.
    w := {w with things := w.things.modify 0 fun t => {t with facts := [("phase","night")]}}
    let mut secret : Array Order := #[]
    for i in own do
      if (w.thing? i).isNone then continue
      let options := (List.range' 1 p.seats).filter fun j => j != i && (w.thing? j).isSome
      for a in ((p.part? (role w i)).map (·.acts)).getD [] do
        let mut why := []
        let mut good : Option Order := none
        for _ in [0:tries] do
          if good.isNone then
            let some x ← act i (p.view w out.notes i) a options why | return out
            match x.getObjValAs? String "target" with
            | .ok t => match ("" :: options.map seat).idxOf? t with
              | some 0 => good := some {who := i,verb := ""}
              | some k => good := some {who := i,verb := s!"{a} {role w i}",target := options[k-1]?}
              | none => why := [s!"'{t}' is no seat that the power can reach"]
            | .error e => why := [e]
        if let some o := good then if o.verb != "" then secret := secret.push o
    w := {w with orders := w.orders ++ secret}
    for _ in [0:3] do (w,s) := step r w s
    w := {w with things := w.things.modify 0 fun t => {t with facts := [("phase","day")]}}
    for _ in [0:2] do
      (w,s) := step r w s
      for i in [1:p.seats+1] do
        if (w.thing? i).any fun t => t.level "health" ≤ 0 then
          w := p.leave w i
          out := {out with notes := out.notes ++ [{day,kind := "left",who := i,text := s!"leaves in the night{if p.reveal then s!" and was {role w i}" else ""}."}]}
    if let some e := p.end? w then met := 1; out := {out with won := some e.name,team := some e.team}
    if met == 1 then break
    -- The talk. The computer players have given their words already.
    let hear (w : World) (notes : List Note) : List Note := notes ++
      w.events.toList.filterMap fun e => if e.kind != "said" then none else e.who.map fun i => {day,kind := "said",who := i,text := spoken e.what}
    for _ in [0:2] do
      (w,s) := step r w s
      out := {out with notes := hear w out.notes}
    for _ in [0:p.rounds] do
      for i in own do
        if (w.thing? i).isNone then continue
        let mut why := []
        let mut good : Option Order := none
        for _ in [0:tries] do
          if good.isNone then
            let some a ← speak i (p.view w out.notes i) why | return out
            match p.readSpeech w i a with
            | .ok o => good := some o
            | .error e => why := [e]
        if let some o := good then
          (w,s) := step r {w with orders := w.orders.push o} s
          out := {out with notes := hear w out.notes}
          (w,s) := step r w s
    -- The vote.
    (w,s) := step r {w with orders := #[{who := 0,verb := "convene",target := some 0,what := "out",amount := 5}]} s
    let mut cards : Array Order := #[]
    for i in own do
      if (w.thing? i).isNone then continue
      let options := (List.range' 1 p.seats).filter fun j => j != i && (w.thing? j).isSome
      let mut why := []
      let mut good : Option Order := none
      for _ in [0:tries] do
        if good.isNone then
          let some a ← choose i (p.view w out.notes i) options why | return out
          match Letter.readVote w i 0 a with
          | .ok o => if o.target == some i then why := ["a seat cannot vote for itself"] else good := some o
          | .error e => why := [e]
      cards := cards.push (good.getD {who := i,verb := "vote"})
    w := {w with orders := w.orders ++ cards}
    for _ in [0:8] do
      (w,s) := step r w s
      for e in w.events do
        if e.kind == "vote" then if let some i := e.who then
          out := {out with notes := out.notes ++
            [{day,kind := "voted",who := i,text := match e.whom with | some j => if j == 0 then "votes for nobody" else s!"votes against {seat j}" | none => "votes for nobody"}]}
        if e.kind == "voted" then if let some j := e.whom then if j != 0 then
          w := p.leave w j
          out := {out with notes := out.notes ++ [{day,kind := "left",who := j,text := s!"leaves by the vote{if p.reveal then s!" and was {role w j}" else ""}."}]}
    if let some e := p.end? w then met := 1; out := {out with won := some e.name,team := some e.team}
    if met == 1 then break
  return {out with alive := (List.range' 1 p.seats).filter fun j => (w.thing? j).isSome}

/-- A game of computer players alone. -/
def alone (seed : Nat) : Result := Id.run (p.play [] (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) seed)
/-- The most questions to `n` speakers. -/
def asks (n : Nat) : Nat := p.limit*n*(p.rounds+1+p.parts.foldl (fun m r => max m r.acts.length) 0)
/-- The game as a text for a person. It shows all roles, so keep it away from the seats. -/
def _root_.Gamelib.World.Rules.People.Table.Result.script (r : Result) : String := "\n".intercalate ((r.notes.map fun n =>
  if n.kind == "day" then s!"Day {n.day}" else s!"{seat n.who} ({r.roles.getD (n.who - 1) ""}){if n.kind == "said" then ": " else " "}{n.text}") ++
    [s!"End: {r.won.getD "no winner"} after {r.days} days."])

/-- A mistake in the data. -/
def issues : List String :=
  let teams := p.parts.map (·.team)
  let names := p.parts.map (·.name)
  (if (tidy p.rules).isEmpty then ["no rules"] else []) ++ (if p.seats < 3 then ["fewer than three seats"] else []) ++ (if p.ends.isEmpty then ["no end"] else []) ++
  (if p.rounds == 0 || p.limit == 0 then ["no talk"] else []) ++ ((names.filter fun n => 1 < names.count n).eraseDups.map (s!"repeated role: {·}")) ++
  (p.parts.flatMap fun r => (if (tidy r.text).isEmpty then [s!"{r.name}: no text"] else []) ++ (if r.count == 0 then [s!"{r.name}: no seat"] else []) ++
    (r.acts.filter fun a => (deed? a).isNone).map (s!"{r.name}: unknown power {·}") ++ (r.sees.filter fun x => !teams.contains x && !names.contains x).map (s!"{r.name}: sees nobody: {·}")) ++
  ((p.bad ++ p.ends.flatMap fun e => e.team :: (if e.gone == "" then [] else [e.gone])).eraseDups.filter (!teams.contains ·)).map (s!"unknown team: {·}") ++
    (if p.bad.isEmpty then ["nobody to find"] else [])

/-- Read a game. All fields must be there, and an unknown field is an error. -/
def ofJson (j : Json) : Except String Party := do
  let p : Party ← fromJson? j
  unless toJson p == j do throw "the game has missing or unknown fields"
  return p
def toText : String := (toJson p).pretty
end Party
end Gamelib.World.Rules.People.Table
