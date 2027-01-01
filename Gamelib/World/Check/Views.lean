import Gamelib.World.Check.Seen
import Gamelib.World.Show.Cue
import Gamelib.World.Show.Input
import Gamelib.World.Show.Screen

/-! Does the player get what the world gives? This file turns the checks of `World.Show` into faults for `guardWorldBrief`, for one run. It finds an order without a key, two orders on one key, an
event
without a picture or a sound, a hit without a warning, a meter that no page shows, and a missing text.

A design without a part leaves its list empty: without `schemes` nobody checks the keys. But `silent` and `hidden` need the names of what the player need not notice, so nothing is left out by
mistake. -/

namespace Gamelib.World.Check
open Show

/-- What the player gives and gets.
* `schemes` are the controls of each device, and `verbs` the orders that a person can give.
* `rows` is the table of cues. `silent` lists the kinds of events that need no cue, and `most` the cues that a channel can show at once.
* `react` is the least time between a cue and the hit that it warns of, in seconds. `target` chooses the things of players.
* `pages` are the screens, `player` is the thing of the player, and `hidden` lists its meters and goods that no page needs to show.
* `texts` holds the texts of all languages. -/
structure Views where
  schemes : List Scheme := []
  verbs : List String := []
  rows : List Row := []
  silent : List String := ["born"]
  most : List (String × Nat) := []
  react : Float := 0.3
  target : State := .stat "sight"
  pages : List Leaf := []
  player : Id := 0
  hidden : List String := []
  texts : Option Texts := none

/-- A run of a game as a list of worlds, for the checks of `World.Show`. -/
def Game.reel {σ : Type} (g : Game σ) (seed : Nat) : Array World :=
  let w := g.begin_ seed
  World.reel g.rules w (w.ticks g.limit) fun w => (g.over w).isSome

/-- What the player of this run does not get. -/
def Views.faults (v : Views) (reel : Array World) : List Fault :=
  let one (kind name text : String) : Fault := ⟨s!"{kind} {name}",text⟩
  let named (i : Id) : String := ((reel[reel.size-1]?).bind (·.things[i]?)).elim s!"{i}" (·.name)
  (if reel.isEmpty then [one "views" "run" "no run was given"] else []) ++
  (missing v.schemes v.verbs (offered v.pages)).map (fun (s,verb) => one "key" s!"{s} {verb}" s!"the controls '{s}' cannot give the order '{verb}'") ++
  (v.schemes.flatMap fun s => s.twice.map fun (a,b) => one "twice" s!"{s.name} {a}" s!"in the controls '{s.name}' one press gives '{a}' and '{b}'") ++
  (if v.rows.isEmpty then [] else
    let shown := (cues v.rows v.most).over reel
    (uncued v.rows reel v.silent).map (fun (k,x,t) => one "mute" (if x == "" then k else s!"{k} {x}")
      s!"no picture and no sound tells the event '{k}' {if x == "" then "" else s!"of '{x}' "}at second {t}") ++
    ((dropped shown).map (·.1)).eraseDups.map (fun a => one "dropped" a s!"'{a}' finds no free place among the other cues") ++
    ((unwarned reel shown v.react v.target).map fun l => match l.source with | some i => named i | none => if l.kind == "" then "the world" else l.kind).eraseDups.map fun n =>
      one "sudden" n s!"a hit by '{n}' comes without a sign at least {v.react} seconds before") ++
  (if v.pages.isEmpty then [] else (unshown v.pages reel v.player v.hidden).map fun n => one "hidden" n s!"no page shows '{n}' of the player") ++
  match v.texts with
  | none => []
  | some t => match t.issues with
    | [] => []
    | l@(i :: _) => [one "texts" "issues" s!"{l.length} texts are missing or do not fit, the first one: {reprStr i}"]

end Gamelib.World.Check
