import Gamelib.Tactic.Brief.Probe.Edit

/-! Check that somebody who has only the brief can build the game. A programmer rebuilt a design of this library from its two files
and had to guess the camera, the units of numbers, the rules that library functions hide and the inputs without a rule.
Each function here finds one of these holes. None of them reads the meaning of a text. -/

namespace Gamelib.DesignDoc
open Lean Meta

/-! ## Questions that every game must answer -/

/-- A question of the person who builds the game. `asks` tells what a full answer holds. -/
structure Brief.Question where
  title : String
  asks : String
  deriving Repr, DecidableEq, Inhabited

/-- The answer to a question: rows of the brief, a decision that is still open, or a reason why the game has no such part. -/
inductive Brief.Answer (K : Type) where
  | rows (keys : List K)
  | undecided (missing : String)
  | absent (reason : String)
  deriving Repr, DecidableEq

namespace Brief.Question

/-- Questions for each game, also for one on paper. -/
def every : List Question := [
  ⟨"Players and things","How many people play, for how long, and on which device or with which pieces?"⟩,
  ⟨"Start and end","What does the start look like, what ends a game, who wins, and what comes next?"⟩,
  ⟨"Order of events","What happens first in a turn or a tick, and what if two things happen at the same time?"⟩,
  ⟨"Look","What do the world, the people and the things look like, so that an artist can draw them?"⟩,
  ⟨"First game","How does a new player learn the rules?"⟩]

/-- Add these questions for a game on a screen. -/
def screen : List Question := [
  ⟨"Camera","Where is the camera, how does it follow, how much does it show, and what does it do at a wall?"⟩,
  ⟨"From input to move","How does a key or a stick become a move of the rules? What happens with an early press, and what does the screen show between two ticks?"⟩,
  ⟨"Screens","Which screens exist, what does each one show, and which way leads out of it?"⟩,
  ⟨"Sounds","Which events have a sound, and which sound wins if many come together?"⟩,
  ⟨"Settings and access","Which settings help people who see, hear or move in another way?"⟩,
  ⟨"Pause and save","What happens if the player pauses, quits or loses power?"⟩]

/-- Add these questions if people play over a network. -/
def network : List Question := [
  ⟨"Finding a game","How do players meet, and who gets which side?"⟩,
  ⟨"Players who leave","What happens to a game if somebody leaves, returns or does nothing?"⟩,
  ⟨"Delay","Who decides what happened, and what does a player see with a slow line?"⟩]

/-- Add these questions for a game on a table. -/
def table : List Question := [
  ⟨"Pieces","Which pieces, cards and boards does somebody print, how many and in which size?"⟩,
  ⟨"Setup","How do the players set up the table and choose who starts?"⟩,
  ⟨"Odd cases","What happens if a deck is empty, pieces run out or two rules disagree?"⟩]

end Brief.Question

/-- List the questions without an answer and the answers that say nothing. -/
def Brief.wholeIssues {K : Type} [DecidableEq K] [ToString K] (rows : List (Brief K)) (questions : List Question)
    (answers : List (String × Answer K)) : List String :=
  (if questions.isEmpty then ["the list of questions is empty"] else []) ++
  (answers.filter fun a => !questions.any (·.title == a.1)).map (s!"unknown question '{·.1}'") ++
  questions.flatMap fun q => match answers.filter (·.1 == q.title) with
    | [] => [s!"question '{q.title}' has no answer. {q.asks}"]
    | [(_,.rows [])] => [s!"question '{q.title}' names no row"]
    | [(_,.rows keys)] => (keys.filter fun k => !rows.any (·.key == k)).map (s!"question '{q.title}' names missing row '{·}'")
    | [(_,.undecided t)] | [(_,.absent t)] => if Text.isBlank t then [s!"question '{q.title}' gives no reason"] else []
    | _ => [s!"question '{q.title}' has more than one answer"]

/-- Require one answer to each question of the person who builds the game. Join the lists of `Brief.Question` that fit the game and
add your own. An answer names rows, tells what is still undecided, or gives the reason why the game has no such part. `admitted` lists the
undecided questions, so a brief cannot hide them. The check cannot read whether a row really answers its question. -/
def guardBriefWhole {K : Type} [DecidableEq K] [ToString K] (rows : List (Brief K)) (questions : List Brief.Question)
    (answers : List (String × Brief.Answer K)) (admitted : List String := []) : Elab.Command.CommandElabM Unit := do
  let undecided := answers.filterMap fun (t,a) => if a matches .undecided _ then some t else none
  throwIssues (Brief.wholeIssues rows questions answers ++
    (undecided.filter (!admitted.contains ·)).map (s!"question '{·}' is undecided") ++
    (admitted.filter (!undecided.contains ·)).map (s!"question '{·}' is listed as undecided, but it has an answer"))

/-! ## Inputs, screens and sounds against the rules -/

/-- The parts of a type: the fields of a structure or the constructors of an inductive type. -/
private def partsOf (type : Name) : MetaM (List Name) := do
  let env ← getEnv
  if isStructure env type then return (getStructureFieldsFlattened env type false).toList
  let some (.inductInfo i) := env.find? type | throwError "'{type}' is neither a structure nor an inductive type"
  return i.ctors.map fun c => c.replacePrefix type .anonymous

/-- Connect a list of the design with the parts of a type of the rules, so that neither side has a part that the other one does not know. Examples:
each control with a field of a move, each entry of a screen with a field of what the player sees, each sound with an event.

* `labels` is the list of the design, for example `controls.map (·.1)`.
* `wires` gives the parts for each label.
* `loose` gives a reason for each label without a part, such as a key that opens the menu.
* `silent` gives a reason for each part without a label, such as a value that the player must find out alone.

`about` names the list in the messages. The check compares names. It cannot see whether a wire makes sense. -/
def guardBriefWires (about : String) (labels : List String) (type : Name) (wires : List (String × List Name))
    (loose : List (String × String) := []) (silent : List (Name × String) := []) : Elab.Command.CommandElabM Unit := do
  let parts ← Elab.Command.liftTermElabM (partsOf type)
  let used := wires.flatMap (·.2)
  let say (text : String) := s!"{about}: {text}"
  throwIssues <| List.map say <|
    (if labels.isEmpty then ["the list is empty"] else []) ++
    ((labels.eraseDups.filter (1 < labels.count ·)).map (s!"'{·}' is repeated")) ++
    ((wires.map (·.1) ++ loose.map (·.1)).filter (!labels.contains ·)).map (s!"unknown entry '{·}'") ++
    (labels.eraseDups.flatMap fun l => match (wires.filter (·.1 == l)).length,(loose.filter (·.1 == l)).length with
      | 0,0 => [s!"'{l}' has no rule in '{type}'. Connect it, remove it or give a reason in `loose`"]
      | 1,0 | 0,1 => []
      | _,_ => [s!"'{l}' stands more than once in `wires` and `loose`"]) ++
    ((wires.filter (·.2.isEmpty)).map (s!"'{·.1}' is connected to nothing")) ++
    ((used ++ silent.map (·.1)).eraseDups.filter (!parts.contains ·)).map (s!"'{type}' has no part '{·}'") ++
    (parts.filter fun p => !used.contains p && !silent.any (·.1 == p)).map (s!"nobody meets '{type}.{·}'. Connect it or give a reason in `silent`") ++
    (silent.filter fun s => used.contains s.1).map (s!"'{type}.{·.1}' is silent and connected") ++
    (((loose.filter fun l => Text.isBlank l.2).map (·.1)) ++ ((silent.filter fun s => Text.isBlank s.2).map (toString ·.1))).map (s!"'{·}' has no reason")

/-! ## Units -/

/-- Whether a type holds a number: `Nat`, `Option Nat`, `Array (Int × Rat)` or an abbreviation of them. A function and a structure of the design do not count. -/
private partial def numeric (type : Expr) : MetaM Bool := do
  let type ← whnfR type
  if type.isForall then return false
  if [``Nat,``Int,``Rat,``Float].any type.isConstOf || type.isAppOf ``Fin then return true
  if [``List,``Array,``Option,``Prod,``Vector].any type.isAppOf then return ← type.getAppArgs.anyM fun a => do
    if (← inferType a).isSort then numeric a else return false
  return false

/-- The numeric fields of a structure, each as `Rules.speed`. An inherited field has the name of the structure that declares it. -/
private partial def numbersOf (type : Name) : MetaM (List Name) := do
  let env ← getEnv
  unless isStructure env type do throwError "'{type}' is not a structure"
  let ctor := getStructureCtor env type
  forallTelescopeReducing ctor.type fun xs _ => do
    let fields := xs.toList.drop ctor.numParams
    (fields.zip (getStructureFields env type).toList).flatMapM fun (x,n) => do
      if let some parent := isSubobjectField? env type n then return ← numbersOf parent
      if ← numeric (← inferType x) then return [type ++ n] else return []

/-- What a number means: its field or definition, its unit and a sentence. -/
structure Brief.Unit where
  name : Name
  unit : String
  meaning : String
  deriving Repr, DecidableEq

/-- Require a unit and a meaning for each numeric field of the structures in `types`. Give the unit in the words of the reader, such as "ticks of 0.2 s", "cm" or
"percent of the damage". A list of numbers needs the meaning of each place. Name an
inherited field after the structure that declares it: `Shard.damage` and not `Shot.damage`. You can add definitions, for example the number of ticks in a second. The check
reads only that each number has an entry. It cannot see a wrong unit. -/
def guardBriefUnits (types : List Name) (units : List Brief.Unit) : Elab.Command.CommandElabM Unit := do
  let fields := (← Elab.Command.liftTermElabM (types.flatMapM fun t => numbersOf t)).eraseDups
  let env ← getEnv
  let named := units.map (·.name)
  throwIssues <| (if types.isEmpty && units.isEmpty then ["no number has a unit"] else []) ++
    (fields.filter (!named.contains ·)).map (s!"'{·}' has no unit") ++
    ((named.eraseDups.filter (1 < named.count ·)).map (s!"'{·}' has more than one unit")) ++
    (units.filter fun u => !fields.contains u.name && !env.contains u.name).map (s!"unknown number '{·.name}'") ++
    (units.filter fun u => Text.isBlank u.unit || Text.isBlank u.meaning).map (s!"'{·.name}' has a blank unit or meaning")

/-! ## Rules that come from the library -/

/-- The areas of the library that hold rules of games. -/
def Brief.areas : List Name := [`Gamelib.World,`Gamelib.Simulation,`Gamelib.Space,`Gamelib.Physics,`Gamelib.Interaction]

/-- Lean makes these definitions for each type. They hold no rule. -/
private def automatic (env : Environment) (c : Name) : Bool :=
  isAuxRecursor env c || isNoConfusion env c || match c with | .str t s => (env.find? t matches some (.inductInfo _)) && ["ctorIdx","toCtorIdx","ofNat","ctorElim","ctorElimType"].contains s | _ => false

/-- A definition that computes something. The name of a type holds no rule. -/
private def ruled (env : Environment) (c : Name) : Bool := match env.find? c with
  | some (.defnInfo d) => !d.type.getForallBody.isSort
  | some (.opaqueInfo d) => !d.type.getForallBody.isSort
  | _ => false

/-- The modules of the library with rules that a design uses, each with its functions. The search starts at `roots` and follows the definitions of the design. Only the areas
of the library that hold rules of games count. A definition belongs to the design if it stands in the current file or in its folder, so run the check there and not in a scratch file. -/
def Brief.borrowed (env : Environment) (roots : List Name) (areas : List Name := Brief.areas) : List (Name × List Name) := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut found : List (Name × List Name) := []
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let own := Brief.Probe.owned env c
    if own then
      if let some v := (env.find? c).bind (·.value? (allowOpaque := true)) then todo := v.getUsedConstants.toList ++ todo
    else if let some i := env.getModuleIdxFor? c then
      let m := env.header.moduleNames[i.toNat]!
      -- Fields, constructors and instances have no rule of their own.
      if areas.any (·.isPrefixOf m) && ruled env c && !env.isProjectionFn c && !c.isInternalDetail && !Meta.isInstanceCore env c && !automatic env c then
        found := if found.any (·.1 == m) then found.map fun (n,l) => if n == m then (n,l ++ [c]) else (n,l) else found ++ [(m,[c])]
  return found

/-- Whether the rules of the design lead to this module at all, also through other modules of the library. -/
private def leadsTo (env : Environment) (roots : List Name) (target : Name) : Bool := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let home := (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
    if home == some target then return true
    if Brief.Probe.owned env c || home.any (`Gamelib).isPrefixOf then
      if let some v := (env.find? c).bind (·.value? (allowOpaque := true)) then todo := v.getUsedConstants.toList ++ todo
  return false

/-- Require a sentence for each module of the library that gives rules to the design. A reader who builds the game in another program does not have the library, so the
sentence must say which rule comes from there, with its rounding, its ties and its odd cases. `said` pairs the name of a module with this text. A missing entry shows
the functions that the design uses. A module that the design reaches only through another module needs no entry, but may have one. A design about
movement or menus adds the area of its rules, such as `Gamelib.Presentation`, to `areas`. The check cannot compare the text with
the code. -/
def guardBriefBorrowed (roots : List Name) (said : List (Name × String)) (areas : List Name := Brief.areas) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let found := Brief.borrowed env roots areas
  throwIssues <| (if roots.isEmpty then ["no definition to start from"] else []) ++
    (roots.filter (!env.contains ·)).map (s!"unknown definition '{·}'") ++
    (roots.filter fun r => env.contains r && !Brief.Probe.owned env r).map (s!"'{·}' stands outside the folder of this file, so the check cannot follow it") ++
    (found.filter fun (m,_) => !said.any (·.1 == m)).map (fun (m,l) => s!"the design takes rules from '{m}' without a word: {", ".intercalate (l.map toString)}") ++
    (said.filter fun (m,_) => !found.any (·.1 == m) && !leadsTo env roots m).map (s!"the design takes no rule from '{·.1}'") ++
    (said.filter fun (_,t) => Text.isBlank t).map (s!"the text about '{·.1}' is blank")

end Gamelib.DesignDoc
