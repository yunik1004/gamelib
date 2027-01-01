import Gamelib.Tactic.Brief.Probe
import Gamelib.Tactic.Brief.World.Topics

/-! One check for the whole brief of a game in one world. It works for each list of rules and never asks for an engine. -/

namespace Gamelib.DesignDoc
open Lean Gamelib.World.Check

/-- What `guardWorldBrief` needs to know about a game. `K` is the type of the row keys.

* `keys` are the keys of the source, `rows` is the brief, and `root` the name of its definition.
* `game` names the definitions with the rules, the things and the settings of the game. The check looks for words in all definitions that they use.
* `seen` holds real runs. Use `Game.look` with several seeds. `faults` are the problems that the checks of `World.Check` found: join `Game.faults`, `Found.faults`, `Rates.faults` and `Pace.faults`.
* `shown` tells about the parts outside of the world, and `verbs` lists all orders that a person can give.
* `answers` gives the rows of each topic.
* `excused` pairs the key of a fault with the reason why it is right for this game.
* `waived` pairs a topic that follows from a word with the reason why it makes no sense here. Nobody can waive a topic that every game needs. -/
structure Brief.Game (K : Type) where
  keys : List K
  rows : List (Brief K)
  root : Name
  game : List Name
  seen : Seen
  faults : List Fault
  shown : Brief.Shown
  verbs : List String := []
  answers : List (String × List K)
  excused : List (String × String) := []
  waived : List (String × String) := []

namespace Brief.Game
variable {K : Type} (g : Game K)

def contents : Contents := ⟨g.seen,g.shown,g.verbs⟩
/-- The topics of this game with the reason of each one. -/
def asks (all : List Ask := Ask.all) : List (Ask × String) :=
  let c := g.contents
  Ask.choose all c ++ (Ask.rest all c).map fun a => (a,s!"the game uses the words {", ".intercalate (a.on.take 6)}{if 6 < a.on.length then " and more" else ""}")
end Brief.Game

/-- Check the words of a game and the problems of its runs, apart from the excused ones. Each excuse needs a reason and a problem.
* The verb of an order that a rule reads in the source counts as heard, also if no order of the runs changed anything.
* `Words.faults` finds words that no rule reads, and words that the design reads and nobody writes. -/
def guardWorldWords (game : List Name) (seen : Seen) (faults : List Fault) (verbs : List String := []) (excused : List (String × String) := []) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let uses := Words.find env game
  let heard (f : Fault) : Bool := f.key.startsWith "verb " && uses.reads ⟨.verb,(f.key.drop 5).toString⟩
  -- The source of the rules knows more about a word than the runs, so its text comes first.
  let found := Words.faults uses (Brief.Probe.owned env) (seen.words.map (·.1)) verbs seen.first.soak ++ faults.filter (!heard ·)
  let found := (found.map (·.key)).eraseDups.filterMap fun k => found.find? (·.key == k)
  throwIssues <| (if game.isEmpty then ["no definition of the game to start from"] else []) ++ (game.filter (!env.contains ·)).map (s!"unknown definition '{·}'") ++
    (found.filter fun f => !excused.any (·.1 == f.key)).map (fun f => s!"{f.text} (key: {f.key})") ++
    (excused.filter fun e => !found.any (·.key == e.1)).map (s!"the excuse for '{·.1}' is about no problem") ++
    (excused.filter fun e => Text.isBlank e.2).map (s!"the excuse for '{·.1}' has no reason")

/-- Check that the rows answer each topic that follows from the contents of the game. See `Brief.Ask` for the demands of a topic. -/
def guardWorldTopics {K : Type} [DecidableEq K] [ToString K] (g : Brief.Game K) (all : List Brief.Ask := Brief.Ask.all) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let c := g.contents
  let asks := g.asks all
  let samples := match env.find? g.root with | some (.defnInfo d) => (Brief.Probe.samples d.value).toList | _ => []
  let texts (r : Brief K) := Brief.textsOf env r.links
  let read (r : Brief K) := samples.flatMap fun (l,e) => if r.sampleLabels.contains l then Brief.textsOf env (e.getUsedConstants.toList) ++ (Brief.textsOf.literals e {}).toList else []
  let keys (t : String) := (g.answers.filter (·.1 == t)).flatMap Prod.snd
  let waived := g.waived.map (·.1)
  let open_ := asks.filter fun (a,_) => a.always || !waived.contains a.title
  let problems := open_.flatMap fun (a,why) => a.issues why c g.rows (keys a.title) texts read
  let answered := open_.filter fun (a,_) => g.rows.any fun r => (keys a.title).contains r.key
  Brief.together [
    throwIssues <| ((g.shown.parts.filterMap fun (n,h) => match h with | .no why => if Text.isBlank why then some s!"the game has no part '{n}', but the reason is blank" else none | .yes => none)) ++
      (waived.filterMap fun t => match asks.find? (·.1.title == t) with
        | none => some s!"the waived topic '{t}' does not belong to this game"
        | some (a,_) => if a.always then some s!"nobody can waive the topic '{t}', because every game needs it" else
          if keys t != [] then some s!"the topic '{t}' is waived and has rows" else none) ++
      (g.waived.filter fun w => Text.isBlank w.2).map (s!"the waived topic '{·.1}' has no reason") ++
      (g.answers.filter fun a => !asks.any (·.1.title == a.1)).map (fun a => s!"topic '{a.1}' does not follow from anything in this game") ++ problems,
    if answered.isEmpty then pure () else guardBriefTopics g.rows (answered.map fun (a,_) => ⟨a.title,a.wants c⟩) (g.answers.filter fun a => answered.any (·.1.title == a.1))]

/-- The whole check of a brief for a game in one world. One error lists all problems:
* `guardBrief`: each row has links and samples, and each sample passes.
* `guardWorldWords`: the words of the rules fit together, and the runs show no open problem.
* `guardWorldTopics`: rows answer all topics that follow from the contents.
* `guardBriefSamples`: each sample fails for some change of the design. `broken`, `swaps`, `fixed`, `tools`, `tries` and `patience` go to this check.

Run `guardBriefAims` and `guardBriefFlow` too. No check reads the meaning of a text or tells whether the game is fun. -/
def guardWorldBrief {K : Type} [DecidableEq K] [ToString K] (g : Brief.Game K) (all : List Brief.Ask := Brief.Ask.all) (broken : List (String × Bool) := []) (swaps : List (String × Name × Name) := [])
    (fixed : List String := []) (tools : List Name := []) (tries : Nat := 48) (patience : Nat := 4) : Elab.Command.CommandElabM Unit :=
  Brief.together [guardBrief g.keys g.rows,guardWorldWords g.game g.seen g.faults g.verbs g.excused,guardWorldTopics g all,
    guardBriefSamples g.rows g.root (fixed := fixed) (tries := tries) (tools := tools) (patience := patience) (broken := broken) (swaps := swaps)]

end Gamelib.DesignDoc
