import VersoManual
import Gamelib.Simulation.Claims
import Gamelib.Space.Reverse
import Gamelib.Verification.Flow
import Gamelib.Verification.FlowRepair
import Gamelib.Verification.FlowRoute
import Gamelib.Verification.FlowRoute.Buttons
import Gamelib.Verification.FlowRoute.Indexed
import Gamelib.Verification.Observation.Availability
import Gamelib.Verification.Reachability.Menu
import Gamelib.Verification.Recovery.Analysis
import Gamelib.Verification.Recovery.Budget
import Gamelib.Verification.Recovery.Worst

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Traps, dead buttons and recovery" =>
%%%
tag := "traps"
%%%

* Buttons: {ref "planning-find-a-missing-menu-input"}[a missing input] and {ref "planning-check-button-availability"}[buttons that the game rejects].
* Rooms: {ref "planning-find-rooms-without-a-way-back"}[rooms without a way back] and {ref "planning-repair-escapes"}[the repair of an escape].
* States: {ref "planning-check-for-an-escape-from-every-reachable-state"}[an escape from every state] and {ref "planning-check-for-a-way-back-without-a-purchase"}[a way back without a purchase].
* Recovery: {ref "planning-check-recovery-after-a-trigger"}[a return after a trigger] and {ref "planning-find-the-longest-return-to-a-goal"}[the longest return].

# Find a missing menu input
%%%
tag := "planning-find-a-missing-menu-input"
%%%

Check a menu against an independent list of candidate inputs. In this game, pressing `true` opens a panel. Pressing `false` closes it, but the panel has no close button.

Import `Gamelib.Verification.Reachability.Menu`.

```lean
namespace PlanningExamples.MissingButton
open Gamelib

def panel : Gamelib.System Bool Bool Unit :=
  ⟨false, fun opened button =>
    if opened == button then none else some ⟨button,[]⟩⟩

def menu (opened : Bool) := if opened then [] else [true]
def repaired (opened : Bool) := [!opened]

#guard panel.findMissingInput menu [false,true] 0 == .cutoff
#guard panel.findMissingInput menu [false,true] 1 == .found [true] true false
#guard panel.findMissingInput menu [true] 2 == .unreachable
#guard panel.findMissingInput repaired [false,true] 2 == .unreachable

example (clear : panel.findMissingInput repaired [false,true] 2 = .unreachable) :
    ∀ s, panel.Reachable s → ∀ a c, panel.step s a = some c → a ∈ repaired s :=
  panel.findMissingInput_covers repaired clear (by intro a; cases a <;> decide)
end PlanningExamples.MissingButton
```

The report gives the shortest setup `[true]`, the open state `true` and the missing input `false`. The limit counts only setup inputs. A zero limit checks the initial state. If several candidates are missing, the first one in candidate order wins.

With only `[true]` as candidates, the search cannot detect the missing close button. An `.unreachable` result excludes omissions among the candidates at all states reachable through the menu. A `.cutoff` excludes them only through the limit. An `.invalidCertificate` gives no guarantee.

Use `findMissingInputBy` for state-dependent candidates. If the candidates include every omitted accepted input at each reachable state, `findMissingInputBy_sound_of_coverage` proves the same bounds for unrestricted play. A path that uses a hidden input must first reach a menu that omits it. Pass the coverage proof from `findMissingInputBy_covers` to {ref "finite-replay-a-progress-failure"}[the safety and playability checks].

# Check both directions of button availability
%%%
tag := "planning-check-button-availability"
%%%

Use `diagnoseAvailability` when the interface may also show buttons that the game rejects. In this example, opening a panel emits signal 1. Closing it emits signals 2 and 3.

Import `Gamelib.Verification.Observation.Availability`.

```lean
namespace PlanningExamples.ButtonAvailability
open Gamelib

def panel : Gamelib.System Bool Bool Nat :=
  ⟨false,fun opened button =>
    if opened == button then none
    else some ⟨button,if opened then [2,3] else [1]⟩⟩

def stale (_ : Bool) := [true]
def hidden (opened : Bool) := if opened then [] else [true]
def repaired (opened : Bool) := [!opened]

#guard panel.diagnoseAvailability stale [] 2 ==
  .rejected [true] true true (.unexpectedRejection true)
#guard panel.diagnoseAvailability hidden [false] 1 == .cutoff
#guard panel.diagnoseAvailability hidden [false] 2 ==
  .failed [true] true false false [2,3] (.unexpectedAcceptance false)
#guard panel.diagnoseAvailabilityBy repaired (fun s => [s]) 2 == .unreachable

def candidates (opened : Bool) := [!opened]

#guard panel.diagnoseAvailabilityByIndexed hidden candidates [false] 2 ==
  .failed [true] true false false [2,3] (.unexpectedAcceptance false)

example (hints : List Bool) (limit : Nat) :
    panel.diagnoseAvailabilityByIndexed hidden candidates hints limit =
      panel.diagnoseAvailabilityBy hidden candidates limit :=
  panel.diagnoseAvailabilityByIndexed_eq hidden candidates hints limit

end PlanningExamples.ButtonAvailability
```

The search tries displayed buttons first, even with an empty candidate list. It then tries extra candidates in order, skipping duplicates. The stale menu still shows the open button after the panel opens. The hidden menu omits the working close button. The second report includes only the signals from closing the panel.

The limit counts the final attempt. Checking the close button takes two inputs. The {ref "planning-find-a-missing-menu-input"}[omission search] counts only the one input needed to open the panel. Both searches return `.cutoff` when the bound stops exploration and `.invalidCertificate` if the result fails verification.

Use `diagnoseAvailabilityBy` for state-dependent candidates. If they include every hidden accepted input at reachable states, `diagnoseAvailabilityBy_sound_of_coverage` proves the shortest failure and exclusion bounds for unrestricted play. Under the same condition, `diagnoseAvailabilityBy_iff` turns `.unreachable` into exact agreement between the menu and the game.

With {name Gamelib.System.diagnoseAvailabilityByIndexed}`diagnoseAvailabilityByIndexed`, list the states whose menus you want to cache on first use. The search checks membership in the button list for each small cached menu. A menu is small if the displayed buttons and extra candidates total at most four entries before deduplication. For longer lists it uses a hash set.

Here `[false]` names only the closed panel. The search still reaches the open panel and reports the missing close button with signals 2 and 3. {name Gamelib.System.diagnoseAvailabilityByIndexed_eq}`diagnoseAvailabilityByIndexed_eq` proves that any hint list preserves the full report.

# Find rooms without a way back
%%%
tag := "planning-find-rooms-without-a-way-back"
%%%

The player can enter the cave from camp. Two rows assign different destinations to the same exit action. The first sends the player back into the cave.

Import `Gamelib.Verification.Flow`.

```lean
namespace PlanningExamples.CaveExit
open Gamelib

def rooms := ["camp", "cave", "tower"]
def doors : Transitions String String :=
  [⟨"camp", "enter", "cave"⟩, ⟨"cave", "exit", "cave"⟩, ⟨"cave", "exit", "camp"⟩]

def report := doors.audit rooms "camp" ["camp"]
#guard report.collisions == [("cave", "exit")]
#guard report.stranded == ["cave"]
#guard report.unreachable == ["tower"]
#guard doors.follow "camp" ["enter", "exit"] == some "cave"
#guard (doors.follow "camp" ["exit", "enter"]).isNone

def fixed : Transitions String String :=
  [⟨"camp", "enter", "cave"⟩, ⟨"cave", "exit", "camp"⟩]
#guard (fixed.audit rooms "camp" ["camp"]).stranded == []

example (room : String) (path : PathTo fixed.effective.neighbors "camp" room) :
    PathTo fixed.effective.neighbors room "camp" := by
  have safe := (fixed.stranded_eq_nil_iff rooms "camp" ["camp"]).mp (by decide)
  simpa using safe room path

example (inputs : List String) (room : String) (h : fixed.follow "camp" inputs = some room) :
    ∃ more, fixed.follow "camp" (inputs ++ more) = some "camp" := by
  have extend := (fixed.stranded_eq_nil_iff_follow rooms "camp" ["camp"]).mp (by decide)
  simpa using extend inputs room h
end PlanningExamples.CaveExit
```

{name Gamelib.Transitions.audit}`Transitions.audit` follows the first matching row for each state and action. {name Gamelib.Transitions.follow}`Transitions.follow` replays the inputs in order. The first trace ends in the cave. The second starts with an exit from camp, where no exit row applies, so the whole trace fails.

{name Gamelib.Transitions.mem_collisions}`Transitions.mem_collisions` counts repeated state and action pairs even when the destinations agree. {name Gamelib.Transitions.mem_undeclared}`Transitions.mem_undeclared` includes references from rows that never win.

The tower cannot trap the player because no route reaches it. Removing the first exit row restores the route to camp.

{name Gamelib.Transitions.stranded_eq_nil_iff}`Transitions.stranded_eq_nil_iff` converts the empty report field into a proof for every reachable room. The player can choose a route back. The theorem allows the player to stay away indefinitely if other actions permit it.

{name Gamelib.Transitions.mem_unreachable}`Transitions.mem_unreachable` covers declared rooms. {name Gamelib.Transitions.mem_stranded}`Transitions.mem_stranded` also covers rooms that appear only in the transition table, the starting room or the goals. A goal has a zero-step route to itself. With no goals, every reachable room is stranded.

Use {name Gamelib.Transitions.stranded_eq_nil_iff_follow}`Transitions.stranded_eq_nil_iff_follow` for recorded inputs. Every accepted trace in the repaired table admits a continuation to camp. A trace that ends at camp needs no further inputs.

## Check every button against a transition table
%%%
tag := "planning-table-buttons"
%%%

Opening the shop should replace the shop button with a back button. One layout leaves the shop button active. Another hides the back button. Both faults need one successful input to reach the shop and a second attempt to expose the mismatch.

Import `Gamelib.Verification.FlowRoute`.

```lean
namespace PlanningExamples.ShopButtons
open Gamelib

def rows : Transitions String String :=
  [⟨"home","shop","store"⟩, ⟨"store","back","home"⟩]

def panel (screen : String) :=
  if screen == "home" then ["shop"] else ["back"]

def stale (screen : String) :=
  if screen == "store" then ["shop","back"] else panel screen

def hidden (screen : String) :=
  if screen == "store" then [] else panel screen

#guard rows.diagnoseAvailability stale "home" 1 == .cutoff
#guard rows.diagnoseAvailability stale "home" 2 ==
  .rejected ["shop"] "store" "shop" (.unexpectedRejection "shop")
#guard rows.diagnoseAvailability hidden "home" 2 ==
  .failed ["shop"] "store" "back" "home" [] (.unexpectedAcceptance "back")

example {path : List String} {screen : String}
    (run : rows.follow "home" path = some screen) (action : String) :
    action ∈ panel screen ↔ ∃ target, rows.step screen action = some target :=
  rows.availability_iff panel "home" 2 (by native_decide) run action

end PlanningExamples.ShopButtons
```

{name Gamelib.Transitions.availabilityAttempts}`Transitions.availabilityAttempts` lists enabled buttons first, then the remaining table actions at that screen. Repeated actions keep their first position. The first matching table row determines the destination. Each action that either side allows appears in the search.

{name Gamelib.Transitions.diagnoseAvailability}`Transitions.diagnoseAvailability` checks both directions. The hidden back action still gets tested because the table accepts it. An action absent on both sides needs no test. {name Gamelib.Transitions.availability_iff}`Transitions.availability_iff` turns an unreachable result into agreement after every successful replay from the chosen start, including the empty replay.

This check compares enabled actions. Use {ref "controls-pointer-availability"}[pointer availability] to check whether a player can click them. For a game with custom step logic, use {ref "verification-button-availability"}[state-dependent attempts].

## Repair enabled buttons across reachable screens
%%%
tag := "planning-repair-buttons"
%%%

The home screen still shows a retired sale button and lacks the shop button. Inside the shop, the receipt screen has no way back. The table defines which actions the UI must offer, so the audit can find both problems even while the shop is inaccessible through the UI.

Import `Gamelib.Verification.FlowRoute`.

```lean
namespace PlanningExamples.RepairButtons
open Gamelib

def rows : Transitions String String :=
  [⟨"home","shop","store"⟩, ⟨"store","buy","receipt"⟩,
   ⟨"store","back","home"⟩, ⟨"receipt","back","store"⟩]

def panel : String → List String
  | "home" => ["sale"]
  | "store" => ["back","buy"]
  | "receipt" => []
  | _ => ["debug"]

def edits := rows.buttonChanges panel "home"
def fixed := Transitions.applyButtonChanges panel edits

#guard rows.reachableStates "home" == ["home","store","receipt"]
#guard edits == [("home",⟨["shop"],["sale"]⟩),("receipt",⟨["back"],[]⟩)]
#guard fixed "store" == ["back","buy"]
#guard fixed "receipt" == ["back"]
#guard fixed "tools" == ["debug"]
#guard rows.buttonChanges fixed "home" == []

#guard Transitions.applyButtonChanges fixed edits "home" == ["shop","shop"]

def saved := Transitions.repeatableButtonChanges edits
def once := Transitions.applyButtonChanges panel saved
def twice := Transitions.applyButtonChanges once saved

#guard twice "home" == ["shop"]
#guard twice "receipt" == ["back"]

example : once = fixed := by
  unfold once saved fixed edits
  rw [Transitions.repeatableButtonChanges_eq_apply]

example : twice = once := by
  unfold twice once saved
  rw [Transitions.apply_repeatableButtonChanges_idem]

def idx := rows.index
#guard (idx.buttonChangesAt panel "home").disable == ["sale"]
#guard (idx.buttonChangesAt panel "receipt").enable == ["back"]

def changes := rows.buttonChanges panel "home"
def layout := Transitions.prepareButtonChanges panel changes
#guard changes == edits
#guard layout.lookup "home" == ["shop"]
#guard layout.lookup "receipt" == ["back"]
#guard layout.lookup "tools" == ["debug"]

example : layout.lookup = fixed := by
  simp only [layout, changes, fixed, edits, Transitions.prepareButtonChanges_eq]

example : rows.buttonChanges layout.lookup "home" = [] :=
  rows.apply_prepareButtonChanges panel "home"

example {path : List String} {screen : String}
    (run : rows.follow "home" path = some screen) (a : String) :
    a ∈ fixed screen ↔ ∃ t, rows.step screen a = some t :=
  (rows.buttonChanges_eq_nil_iff fixed "home").mp (rows.apply_buttonChanges panel "home") path screen run a

end PlanningExamples.RepairButtons
```

{name Gamelib.Transitions.buttonChanges}`Transitions.buttonChanges` checks the start and all states reachable through first-match table transitions. It needs no depth limit. Screens appear in first mention order after the start. Each affected screen gets one pair of lists. Enable missing actions in table order and disable stale actions in button order.

{name Gamelib.Transitions.applyButtonChanges}`Transitions.applyButtonChanges` returns a new button function. It removes every occurrence of a disabled action, preserves the order and multiplicity of retained actions and appends new actions. Unlisted screens keep their original buttons. The transition table stays unchanged.

If the game might retry a saved patch, convert it with {name Gamelib.Transitions.repeatableButtonChanges}`repeatableButtonChanges` before saving. Reapplying the original edits adds a second shop button. For each screen, {name Gamelib.Transitions.ButtonChanges.repeatable}`ButtonChanges.repeatable` removes existing copies of the actions to enable before appending the saved list. Buttons outside the edit keep their order and multiplicity.

For edits generated from this table and applied to the original panel, {name Gamelib.Transitions.repeatableButtonChanges_eq_apply}`repeatableButtonChanges_eq_apply` proves that conversion preserves the first result. {name Gamelib.Transitions.apply_repeatableButtonChanges_idem}`apply_repeatableButtonChanges_idem` proves that a retry leaves the result unchanged. Use {name Gamelib.Transitions.ButtonChanges.apply_repeatable_idem}`ButtonChanges.apply_repeatable_idem` for a single screen.

For individual screens, build {name Gamelib.Transitions.index}`Transitions.index` once and reuse it for both lookups. {name Gamelib.Transitions.index_buttonChangesAt}`index_buttonChangesAt` proves that each lookup gives the same edits as the table. For all reachable screens, use {name Gamelib.Transitions.buttonChanges}`buttonChanges`. Call {name Gamelib.Transitions.prepareButtonChanges}`prepareButtonChanges` once. Keep the resulting {name Gamelib.Transitions.ButtonLayout}`ButtonLayout` and use `layout.lookup` to share the edit index across screens.

{name Gamelib.Transitions.prepareButtonChanges_eq}`prepareButtonChanges_eq` shows that the prepared layout gives the same buttons as `applyButtonChanges` on any screen. {name Gamelib.Transitions.apply_prepareButtonChanges}`apply_prepareButtonChanges` proves that checking the repaired layout from the same start returns no further edits.

{name Gamelib.Transitions.buttonChangesAt_minimal}`Transitions.buttonChangesAt_minimal` proves that any edit using these operations to restore agreement on a screen must include each reported change. This guarantee concerns action membership. It leaves button placement, labels and duplicate retained controls to the UI design.

Reuse one layout for retries of the same saved patch. For a sequence of different patches, pass the batches to {name Gamelib.Transitions.prepareButtonBatches}`prepareButtonBatches` in release order. You can rebuild the layout from the original panel and the saved edits without loading a transition table.

Import `Gamelib.Verification.FlowRoute.Buttons`.

```lean
namespace PlanningExamples.ButtonBatches
open Gamelib

def panel : String → List String
  | "home" => ["sale"]
  | "receipt" => []
  | _ => ["debug"]

def batches : List (List (String × Transitions.ButtonChanges String)) :=
  [[("home", ⟨["market"], ["sale"]⟩), ("home", ⟨["promo"], []⟩)],
   [("home", ⟨["shop"], ["market"]⟩), ("receipt", ⟨["back"], []⟩)]]

def upgraded := Transitions.prepareButtonBatches panel batches
#guard upgraded.lookup "home" == ["shop"]
#guard upgraded.lookup "receipt" == ["back"]
#guard upgraded.lookup "tools" == ["debug"]
#guard (Transitions.prepareButtonBatches panel batches.reverse).lookup "home" == ["shop", "market"]

example : upgraded.lookup = batches.foldl Transitions.applyButtonChanges panel :=
  Transitions.prepareButtonBatches_eq panel batches

end PlanningExamples.ButtonBatches
```

Only the first edit for each screen in each batch applies. The first batch replaces `sale` with `market` and skips the second home edit, so `promo` never appears. The second batch replaces `market` with `shop`. Reversing the batches leaves both buttons on the home screen.

Preparation computes the buttons for affected screens up front. Later lookups avoid a chain of patch functions. {name Gamelib.Transitions.prepareButtonBatches_eq}`prepareButtonBatches_eq` proves that the resulting layout matches applying each batch in turn.

## Reproduce a trap with the fewest inputs
%%%
tag := "planning-shortest-trap"
%%%

A one-way lift leaves the lobby. The player can also enter a gallery and walk back through a hall. The gallery takes two moves to escape, while the lift has no return route.

Import `Gamelib.Verification.Flow`.

```lean
namespace PlanningExamples.Lift
open Gamelib

def mapRows : Transitions String String :=
  [⟨"lobby", "walk", "gallery"⟩, ⟨"gallery", "turn", "hall"⟩,
   ⟨"hall", "return", "lobby"⟩, ⟨"gallery", "descend", "pit"⟩,
   ⟨"lobby", "lift", "pit"⟩]

#guard mapRows.findStranded "lobby" ["lobby"] 0 == .cutoff
#guard mapRows.findStranded "lobby" ["lobby"] 1 == .found ["lift"]
#guard mapRows.diagnoseStranded "lobby" ["lobby"] 1 == .found ["lift"] "pit" ["pit"]
#guard mapRows.follow "lobby" ["lift"] == some "pit"
#guard mapRows.findStranded "pit" ["lobby"] 0 == .found []
#guard mapRows.findRoute "gallery" 2 (· == "lobby") == .found ["turn", "return"]

def repaired := mapRows ++ [Edge.mk "pit" "climb" "hall"]
#guard repaired.findStranded "lobby" ["lobby"] 1 == .unreachable
end PlanningExamples.Lift
```

{name Gamelib.Transitions.findStranded}`Transitions.findStranded` bounds the number of inputs to reach the trap. It considers escape paths of any finite length. The repaired pit remains safe even though climbing out and returning to the lobby takes two inputs. The search checks the start before consuming input and breaks ties in table order.

{name Gamelib.Transitions.findStranded_sound}`Transitions.findStranded_sound` proves that a returned trace is shortest and admits no continuation to a goal. A cutoff rules out traces through the inclusive limit. An unreachable result rules them out at every depth. An invalid certificate gives no guarantee. Use {name Gamelib.Transitions.findRoute}`Transitions.findRoute` with a state predicate to search for a specific destination. Both searches require a hashable state type.

Use `diagnoseStranded` to see the endpoint and the states still reachable from it. The pit has no outgoing edge, so the list contains only the pit itself. `diagnoseStranded_route` proves that this report preserves the path and status of `findStranded`.

## Reuse a transition table for replay and route searches
%%%
tag := "planning-index-transitions"
%%%

Two rows bind the lobby lift to different rooms. The first sends the player to the gallery, so the later vault binding never applies. Both the lift and the stairs lead to the roof in two moves.

Import `Gamelib.Verification.FlowRoute.Indexed`.

```lean
namespace PlanningExamples.Lobby
open Gamelib

def edges : Transitions String String :=
  [⟨"lobby", "lift", "gallery"⟩, ⟨"lobby", "stairs", "hall"⟩,
   ⟨"lobby", "lift", "vault"⟩, ⟨"gallery", "climb", "roof"⟩,
   ⟨"hall", "climb", "roof"⟩]

def idx := edges.index

#guard idx.step "lobby" "lift" == some "gallery"
#guard idx.actionsAt "lobby" == ["lift", "stairs"]
#guard idx.effective.neighbors "lobby" == ["gallery", "hall"]
#guard idx.follow "lobby" ["lift", "climb"] == some "roof"
#guard idx.follow "lobby" ["stairs", "climb"] == some "roof"
#guard idx.follow "lobby" ["lift", "stairs"] == none
#guard idx.findRoute "lobby" 2 (· == "roof") == .found ["lift", "climb"]
#guard idx.findRoute "lobby" 1 (· == "roof") == .cutoff
#guard idx.findRoute "lobby" 3 (· == "vault") == .unreachable

example (start : String) : idx.system start = edges.system start :=
  edges.index_system start

end PlanningExamples.Lobby
```

Build {name Gamelib.Transitions.index}`Transitions.index` once when states and actions both support hashing. The lift wins the tie because it appears first in the table. Rebuild the index when the table changes.

{name Gamelib.Transitions.index_step}`index_step` and {name Gamelib.Transitions.index_actionsAt}`index_actionsAt` preserve the first binding and the order of distinct actions. {name Gamelib.Transitions.index_effective}`index_effective` preserves the resulting network. Use {name Gamelib.Transitions.index_follow}`index_follow` and {name Gamelib.Transitions.index_findRoute}`index_findRoute` to transfer replay and search results between the index and the original table.

## Separate reachable traps from rooms the player cannot enter
%%%
tag := "planning-indexed-audit"
%%%

The lobby lift drops the player into a pit with no return. The attic has no way back either, but the player cannot enter it from the lobby. A second lift binding names an undeclared vault.

Import `Gamelib.Verification.Flow`, `Gamelib.Space.Reverse`.

```lean
namespace PlanningExamples.ReturnToLobby
open Gamelib

def rooms := ["lobby", "hall", "pit", "attic"]
def rows : Transitions String String :=
  [⟨"lobby", "lift", "pit"⟩, ⟨"lobby", "lift", "vault"⟩,
   ⟨"lobby", "walk", "hall"⟩, ⟨"hall", "back", "lobby"⟩]

def report := rows.audit rooms "lobby" ["lobby"]

#guard report.collisions == [("lobby", "lift")]
#guard report.undeclared == ["vault"]
#guard report.unreachable == ["attic"]
#guard report.stranded == ["pit"]
#guard rows.effective.cannotReach rooms ["lobby"] == ["pit", "attic"]

def tunnels := rows ++
  [⟨"cave", "crawl", "pit"⟩, ⟨"pit", "drop", "ledge"⟩, ⟨"ledge", "cross", "cave"⟩]

#guard tunnels.findStranded "lobby" ["lobby"] 0 == .cutoff
#guard tunnels.findStranded "lobby" ["lobby"] 1 == .found ["lift"]
#guard tunnels.reachableStates "pit" == ["pit", "cave", "ledge"]
#guard tunnels.diagnoseStranded "lobby" ["lobby"] 1 ==
  .found ["lift"] "pit" ["pit", "cave", "ledge"]

def repaired := tunnels ++ [Edge.mk "pit" "climb" "lobby"]
#guard repaired.findStranded "lobby" ["lobby"] 0 == .unreachable

end PlanningExamples.ReturnToLobby
```

{name Gamelib.Transitions.audit}`audit` checks references in all rows, including the vault binding that loses to the first lift row. Only the winning binding controls movement. The report lists the attic under `unreachable` and the pit under `stranded`. The compiled audit indexes the table first.

To check escape routes regardless of where the player starts, use {name Gamelib.Network.cannotReach}`Network.cannotReach`. The room list here is closed under {name Gamelib.Transitions.effective}`effective` because every winning move stays inside it. Under that condition, {name Gamelib.Network.mem_cannotReach}`mem_cannotReach` characterizes the listed rooms with no path to any goal. The lobby itself has a zero-step path.

The tunnels let the player move around below the lobby. {name Gamelib.Transitions.findStranded}`findStranded` limits the inputs to enter a trap. At limit zero, `.cutoff` rules out a trap at the start. One input reveals the lift. After the player can climb back, `.unreachable` rules out a reachable trap at any depth, even with the limit set to zero.

{name Gamelib.Transitions.diagnoseStranded}`diagnoseStranded` includes the rooms still accessible from the pit. {name Gamelib.Transitions.reachableStates}`reachableStates` puts the starting room first, then lists reachable rooms in order of first mention in the table. The cave appears before the ledge even though the player must cross the ledge to reach it.

## Repair escape routes within a budget
%%%
tag := "planning-repair-escapes"
%%%

A lift drops the player into a pit. A direct return costs five units of level design work. Two smaller changes cost one each. A free shortcut from the lobby opens a second trap.

Import `Gamelib.Verification.FlowRepair`.

```lean
namespace PlanningExamples.EscapeRepair
open Gamelib

def current : Transitions String String := [⟨"lobby", "lift", "pit"⟩]
def options : Transitions String String :=
  [⟨"pit", "warp", "lobby"⟩, ⟨"pit", "climb", "hall"⟩,
   ⟨"hall", "walk", "lobby"⟩, ⟨"lobby", "slide", "cellar"⟩]

def cost (row : Edge String String) : Nat :=
  match row.action with
  | "warp" => 5
  | "slide" => 0
  | _ => 1

def repair := current.repairEscapes? "lobby" ["lobby"] options cost
#guard (repair 1).isNone
#guard (repair 5).map (List.map Edge.action) == some ["climb", "walk"]
#guard (repair 2).any fun rows =>
  (current ++ rows).follow "lobby" ["lift", "climb", "walk"] == some "lobby"
#guard ((current ++ options).audit [] "lobby" ["lobby"]).stranded == ["cellar"]

def waits : Transitions String String :=
  (List.range 40).map fun i => ⟨"pit", s!"wait{i}", "pit"⟩

#guard current.blockedEscapes "lobby" ["lobby"] waits cost 40 == ["pit"]
#guard current.blockedEscapes "lobby" ["lobby"] options cost 1 == []
#guard (current.repairEscapes? "lobby" ["lobby"] waits cost 40).isNone
#guard (current.repairEscapes? "lobby" ["lobby"] options cost 1).isNone
#guard (current.repairEscapes? "lobby" ["lobby"] options cost 2).map
  (List.map Edge.action) == some ["climb", "walk"]

example (proposals : Transitions String String) (budget : Nat)
    (blocked : current.blockedEscapes "lobby" ["lobby"] proposals cost budget ≠ []) :
    current.repairEscapes? "lobby" ["lobby"] proposals cost budget = none :=
  current.blockedEscapes_sound "lobby" ["lobby"] proposals cost budget blocked

end PlanningExamples.EscapeRepair
```

Append the returned rows in order. {name Gamelib.Transitions.follow_append_rows}`Transitions.follow_append_rows` proves that every previously accepted trace keeps its endpoint. An existing row takes priority over a proposed row with the same source and action.

{name Gamelib.Transitions.repairEscapes?}`repairEscapes?` checks the original table first. If the player can reach a goal from every reachable room, it returns `some []` without examining proposals.

Otherwise, it checks whether the proposals could give every originally reachable room a route to a goal. The lobby already counts as a goal, but the player can take the lift to the pit. All 40 proposed wait actions leave the player there, so the check rules out a repair without trying subsequences.

Use {name Gamelib.Transitions.blockedEscapes}`blockedEscapes` to list the rooms that fail this check in the original reachability order. By {name Gamelib.Transitions.blockedEscapes_sound}`blockedEscapes_sound`, a single listed room rules out every affordable repair.

An empty list leaves the question open. The preliminary search keeps the first existing binding for each room and action. For unbound pairs it considers all individually affordable proposals, even conflicting ones. With a budget of one, the search sees both `climb` and `walk`, but together they cost two.

The search drops proposals that exceed the budget or repeat a binding from the original table. It keeps competing proposals for a new binding because skipping the first can make a later one usable. When the preliminary check passes, the search uses indexed audits to test subsequences of the remaining proposals.

{name Gamelib.Transitions.repairEscapes_spec}`Transitions.repairEscapes_spec` guarantees minimum total cost among the supplied subsequences. Ties favor skipping the first row where two choices differ. The budget includes its endpoint. An empty list means the current table already works. A result of `none` rules out affordable repairs using these proposals. With no goals, even the empty trace has no continuation to a goal.

Keep the candidate list small. The search can check exponentially many subsequences because adding another row can create a new trap. Use {ref "planning-shortest-trap"}[the shortest trap search] to investigate an unsuccessful design.

# Check for an escape from every reachable state
%%%
tag := "planning-check-for-an-escape-from-every-reachable-state"
%%%

A menu opens settings with `true` and returns home with `false`. Disabling the return action traps the player after a single input. The initial state already satisfies the goal, so checking only whether the player can reach home at least once would miss the bug.

Import `Gamelib.Verification.Recovery.Analysis`.

```lean
namespace PlanningExamples.CheckForAnEscapeFromEveryReachableState
open Gamelib

def menu (broken : Bool) : Gamelib.System Bool Bool Unit :=
  ⟨false,fun shown openIt =>
    if shown == openIt || (shown && broken) then none else some ⟨openIt,[]⟩⟩

def keys := [false,true]
def home (shown : Bool) := !shown

private def checkResult1 : Bool :=
  match (menu true).recovery keys 1 home with
    | .trapped path => path == [true]
    | _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match (menu false).recovery keys 1 home with
    | .safe distances =>
      distances[true]? == some 1 &&
      (menu false).recoveryKeys keys distances true == [false]
    | _ => false
#guard checkResult2
end PlanningExamples.CheckForAnEscapeFromEveryReachableState
```

Pass the allowed actions, an inclusive exploration depth and a goal predicate. Use the same check on a controller from `Panel.modalController` with a goal such as `fun x => x.1.callers.isEmpty` to check whether the player can close all dialogs.

:::table +header
*
  * Result
  * Meaning
*
  * `.safe distances`
  * Every reachable state has a route to a goal. The table gives the minimum number of actions from each such state.
*
  * `.trapped path`
  * Replaying the path reaches a state from which no continuation can reach a goal, even beyond the search limit.
*
  * `.cutoff`
  * The search reached its limit without certifying a trap or recovery from every state.
*
  * `.invalidCertificate`
  * Verification failed. The result gives no verdict.
:::

The search follows transitions backward from goals. It also treats edges leaving the explored region as possible exits. A closed trap on another branch can still yield a witness. All guarantees concern the supplied actions. A player who can exit may still choose to stay indefinitely.

`recovery_sound` proves the trap guarantee or validates the distance table. For a checked table, `recovery_replay` covers every successful replay. `recovery_witness` and `recovery_distance` prove that the recorded length is attainable and minimal. `mem_recoveryKeys` characterizes the first actions of all shortest escapes. At a goal the distance is zero and the list is empty.

# Check for a way back without a purchase
%%%
tag := "planning-check-for-a-way-back-without-a-purchase"
%%%

A shop opens with Confirm. Pressing Confirm again buys the item and closes the shop. A controller with only that key can reach home, but the player cannot cancel.

Import `Gamelib.Verification.Recovery.Worst`.

```lean
namespace PlanningExamples.CheckForAWayBackWithoutAPurchase
open Gamelib

def shop : Gamelib.System Bool String String where
  initial := false
  step shown key := match shown,key with
    | false,"Confirm" => some ⟨true,["open"]⟩
    | true,"Confirm" => some ⟨false,["charge"]⟩
    | true,"Back" => some ⟨false,["cancel"]⟩
    | _,_ => none

def freeReturn (_ : Bool) (_ : String) (out : Change Bool String) :=
  !out.signals.contains "charge"

private def checkResult1 : Bool :=
  match shop.recoveryWith ["Confirm"] 1 (!·) freeReturn with
    | .trapped path => path == ["Confirm"]
    | _ => false
#guard checkResult1

def keys := ["Confirm","Back"]
#guard shop.worstRecoveryWith keys 1 (!·) freeReturn == .longest ["Confirm"] ["Back"]
private def checkResult2 : Bool :=
  match shop.recoveryWith keys 1 (!·) freeReturn with
    | .safe dist => (shop.permitting freeReturn).recoveryPath keys dist true == some ["Back"]
    | _ => false
#guard checkResult2
end PlanningExamples.CheckForAWayBackWithoutAPurchase
```

`System.recoveryWith` explores every setup allowed by the supplied keys. The return rule sees the state before each step, the input and the resulting state and events. It applies only on the way back. To protect inventory, for example, compare the item count before and after each step. A temporary decrease fails such a rule even if a later step replaces the item.

Use `worstRecoveryWith` to find the screen that takes the most inputs to leave under the return rule. In the example, Confirm opens the shop and Back closes it without charging the player. For a `.longest setup escape` result, replay `setup ++ escape` on the original system. The rule applies only to `escape`. The exploration limit bounds the setup length. A return may take more steps.

`worstRecoveryWith_sound` proves that the escape is shortest for that screen and that every reachable state has a permitted escape at least as short. No shorter setup reaches a state with the same maximum. `worstRecoveryWith_replay` proves that the combined replay reaches the goal and emits the setup events followed by the return events.

A `.trapped` path reaches a state with no permitted return of any length. For a `.safe` table, use `recoveryKeys` or `recoveryPath` on `shop.permitting freeReturn`. Querying the original system could recommend a forbidden action that happens to decrease the distance. The cutoff and certificate results have the same meanings as in `recovery`.

`recoveryWith_sound` checks the trap or the distance table, including coverage of setup moves. `recoveryWith_path` proves that after every successful setup the suggested path is shortest among permitted returns. It replays with the same final state and events on the original system.

# Check recovery after a trigger
%%%
tag := "planning-check-recovery-after-a-trigger"
%%%

Use `System.recoveryWhen` when only some reachable states carry an
obligation. Here every player who earned a parcel must have a way to
collect it. Players who skipped the quest never earned it. Checking for
a route to payment from every state would flag that branch too.

Import `Gamelib.Simulation.Claims`, `Gamelib.Verification.Recovery.Worst`.

```lean
namespace PlanningExamples.CheckRecoveryAfterATrigger
open Gamelib

inductive Stage where
  | start | skipped | full | space
  deriving DecidableEq, Hashable

inductive Move where
  | skip | finish | clear
  deriving DecidableEq

def parcel : Claims Stage Move Unit Unit where
  game := ⟨.start,fun s a => match s,a with
    | .start,.inl .skip => some ⟨.skipped,[]⟩
    | .start,.inl .finish => some ⟨.full,[]⟩
    | .full,.inl .clear => some ⟨.space,[]⟩
    | .space,.inr () => some ⟨.full,[()]⟩
    | _,_ => none⟩
  eligible := fun s _ => s == .full || s == .space

def game := parcel.system []
def actions : List (Move ⊕ Unit) := [.inl .skip,.inl .finish,.inl .clear,.inr ()]
def paid (s : Stage × List Unit) := s.2.contains ()
def pending (s : Stage × List Unit) := parcel.eligible s.1 () && !paid s

#guard game.worstRecoveryWhen actions 5 pending paid ==
  some (.longest [.inl .finish] [.inl .clear,.inr ()])

private def checkResult1 : Bool :=
  match game.recoveryWhen actions 5 pending paid with
    | .safe [.inl .finish] dist =>
      game.recoveryPath actions dist (.full,[]) == some [.inl .clear,.inr ()]
    | _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match game.recoveryWhen actions 5 pending paid
      (fun _ a _ => a != .inl .clear) with
    | .trapped [.inl .finish] => true
    | _ => false
#guard checkResult2
end PlanningExamples.CheckRecoveryAfterATrigger
```

The optional rule limits only the continuation. To replay a suggested
route under that rule, use `(game.permitting allow).recoveryPath` with the
returned table and the same actions. Dropping the trigger during recovery
does not discharge the obligation. The continuation must reach the goal.

`System.recoveryWhen_sound` proves the following results for the supplied
actions and rules.

- `.inactive` means no input sequence reaches the trigger.
- `.safe setup dist` supplies a shortest path to a trigger and a table
  that yields a shortest permitted route from every reachable trigger state
  (`System.recoveryWhen_optimal`).
  The player can choose that route. They can also postpone the goal.
- `.trapped setup` supplies a path to a trigger from which no permitted
  continuation of any length reaches the goal.
- `.cutoff` and `.invalidCertificate` leave the question open.

## Measure the largest number of required inputs
%%%
tag := "planning-measure-the-largest-number-of-required-inputs"
%%%

In the parcel example, a player with space needs one action to claim the
reward. A player with a full inventory needs two. The result
`some (.longest setup rest)` gives the shortest setup for a worst case and a
shortest continuation from there. Only `rest.length` counts toward the input
budget. Replay `setup ++ rest` to reproduce both parts.
{name Gamelib.System.worstRecoveryWhen_replay}`System.worstRecoveryWhen_replay` proves that the setup reaches a trigger and the return reaches the goal. The combined replay preserves both signal lists in order, including duplicates.

`System.worstRecoveryWhen_longest` proves that every reachable trigger state
admits a permitted continuation of at most `rest.length` actions and that
the reported state requires that many. A shorter setup can only reach a
trigger with a smaller minimum. Players who take detours can use more inputs.

Use {name Gamelib.System.worstRecoveryWhen_sound}`System.worstRecoveryWhen_sound` to handle all search results. If every trigger already satisfies the goal, the continuation is empty.
`none` means the trigger is unreachable. A trapped result retains the setup
that leads to the trap. Cutoff and certificate failures provide no bound.

See the example in {ref "planning-check-recovery-after-a-trigger"}[Check recovery after a trigger].

## Find the shortest setup that misses an input budget
%%%
tag := "planning-find-the-shortest-setup-that-misses-an-input-budget"
%%%

A player who opens a menu from the map must be able to return to the map
in one action. The same rule applies to the journal. A shortcut always
opens the map, so it helps only players who started there.

Import `Gamelib.Verification.Recovery.Budget`.

```lean
namespace PlanningExamples.FindTheShortestSetupThatMissesAnInputBudget
open Gamelib

inductive Screen where
  | map | journal
  deriving DecidableEq, Hashable

inductive Button where
  | journal | openMenu | back | shortcut
  deriving DecidableEq

abbrev View := Screen × Nat

def ui : Gamelib.System View Button Unit where
  initial := (.map,0)
  step s a := match a with
    | .journal => if s.2 == 0 then some ⟨(.journal,0),[]⟩ else none
    | .openMenu => some ⟨(s.1,min 2 (s.2+1)),[]⟩
    | .back => some ⟨(s.1,s.2-1),[]⟩
    | .shortcut => some ⟨(.map,0),[]⟩

def buttons := [Button.journal,.openMenu,.back,.shortcut]
def inMenu (s : View) : Bool := s.2 > 0
def returned (start last : View) := start.1 == last.1 && last.2 == 0

#guard ui.recoveryMiss buttons 4 inMenu returned (fun _ => 1) ==
  .found [.journal,.openMenu,.openMenu]
#guard ui.recoveryMiss buttons 4 inMenu returned
    (fun s => if s.1 == .journal then 2 else 1) == .unreachable
end PlanningExamples.FindTheShortestSetupThatMissesAnInputBudget
```

The first argument to `returned` stays fixed throughout the return.
The budget counts only return actions. An optional final predicate can
restrict which transitions are legal during the return. A zero budget
requires the goal to hold at the trigger itself.

`System.recoveryMiss_sound` certifies a shortest failing setup for
`.found`. A failure can mean the route is too long or that no route exists.
`.unreachable` excludes failures at all depths, including when the trigger
never fires. `.cutoff` excludes failures through the inclusive setup limit.
`System.recoveryMiss_pass` gives a continuation within budget for each
trigger covered by either result. An invalid certificate gives no guarantee.

The search checks each trigger state with a separate bounded search.
For one state use `System.canEscape`. For a shared goal and distances
from every trigger, use `System.recoveryWhen`.

# Find the longest return to a goal
%%%
tag := "planning-find-the-longest-return-to-a-goal"
%%%

A quick menu jumps directly from home to any of three screens. The back button moves up only one level. A player can reach screen 3 in one press and needs three more to return.

Import `Gamelib.Verification.Recovery.Worst`.

```lean
namespace PlanningExamples.FindTheLongestReturnToAGoal
open Gamelib

def screens : Gamelib.System Nat Nat Unit where
  initial := 0
  step s a :=
    if s == 0 && a ≤ 3 then some ⟨a,[]⟩
    else if a == 0 then some ⟨s-1,[]⟩ else none

def keys := [0,1,2,3]
#guard screens.worstRecovery keys 1 (· == 0) == .longest [3] [0,0,0]
private def checkResult1 : Bool :=
  match screens.recovery keys 1 (· == 0) with
    | .safe distances =>
      screens.recoveryPath keys distances 2 == some [0,0] &&
      screens.recoveryPath keys distances 0 == some [] &&
      screens.recoveryPath keys distances 4 == none
    | _ => false
#guard checkResult1
end PlanningExamples.FindTheLongestReturnToAGoal
```

`worstRecovery` maximizes the shortest escape length over all reachable states. The input limit bounds the search from the initial state. The escape itself can take more inputs. The result `.longest setup escape` lets you replay the setup and then the escape. The theorem `worstRecovery_sound` proves that no shorter escape works there and that every reachable state has an escape at least as short. Every shorter setup admits a strictly shorter escape. These claims cover the supplied actions.

The search preserves `.trapped`, `.cutoff` and `.invalidCertificate` from `recovery`. It checks the maximum with a second forward search after validating the distance table. For repeated queries from specific states, keep the table from `.safe` and pass it to `recoveryPath` with the same actions. It follows the first distance-decreasing action in list order at each step. `recoveryPath_spec` proves that the path reaches the goal in the recorded number of actions for each state in a checked table.

See {ref "economy-sum-production-and-consumption-over-many-cycles"}[production over many cycles] to measure resource changes along a repeating route.
