import VersoManual
import Gamelib.Interaction.Chord
import Gamelib.Interaction.Keymap
import Gamelib.Interaction.Policy
import Gamelib.Interaction.Rebinding
import Gamelib.Interaction.Remap
import Gamelib.Verification.Response

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Key bindings" =>
%%%
tag := "controls-bindings-and-replay"
%%%

* Chords: {ref "controls-chords"}[overlapping chords] and {ref "controls-rebind-chords"}[a rebinding that keeps each move].
* Fewer keys: {ref "controls-reduce-the-number-of-physical-controls"}[fewer physical controls] and {ref "controls-minimize-effort-across-a-replay"}[less effort].
* Checks: {ref "controls-replay-the-same-actions-after-rebinding"}[the same actions after a change] and {ref "controls-find-an-action-lost-after-rebinding"}[a lost action].

# Check overlapping key chords
%%%
tag := "controls-chords"
%%%

Use Space to dodge and Shift+Space to roll. If the dodge rule checks only Space, both rows claim Shift+Space. Forbid Shift on the dodge row to separate the two moves.

Import `Gamelib.Interaction.Chord`.

```lean
namespace ControlsExamples.Chords
open Gamelib Gamelib.Keymap

def space : Chord String := { trigger := "Space" }
def roll : Chord String := { space with required := ["Shift"] }
def dodge : Chord String := { space with forbidden := ["Shift"] }

def controls (first : Chord String) :=
  Chord.binding [⟨["field"],first,"dodge"⟩,⟨["field"],roll,"roll"⟩]

#guard space.overlap? roll == some ("Space",["Shift"])
#guard (controls space).resolve "field" ("Space",["Shift"]) == none
#guard dodge.overlap? roll == none

def keys : Timeline Nat (KeyChange String) :=
  [⟨4,"Shift",true⟩, ⟨4,"Space",true⟩, ⟨5,"Space",true⟩,
   ⟨6,"Shift",false⟩, ⟨6,"Space",false⟩, ⟨7,"Space",true⟩]

def moves := (Chord.edges keys).filterMap fun row =>
  (controls dodge).resolve "field" (row.1.key,row.2)

#guard moves == ["roll","dodge"]
end ControlsExamples.Chords
```

At tick 4, Shift precedes Space in the recording. At tick 5, the repeated key-down adds no move. After releasing both keys, the player presses Space alone at tick 7.

Use `Chord.overlap?` to get one press and held-key list that match both rows. It checks the key conditions alone. Use `Chord.compatible` to account for contexts. By `Chord.compatible_iff`, pairwise compatibility means at most one row matches each input in each context. `Chord.binding` returns `none` for zero or multiple matches, even when two rows name the same action.

`Keymap.rebind` compares keys for equality, so it can assign both `space` and `roll` in the same context. Use {ref "controls-rebind-chords"}[chord rebinding] to prevent that conflict.

# Rebind chords without losing a move
%%%
tag := "controls-rebind-chords"
%%%

The player wants Space for dodge and Shift+Space for roll. A dodge rule that ignores Shift would block the roll. Give the player two alternatives. They can restrict dodge to presses without Shift, or move roll to R.

Import `Gamelib.Interaction.Chord`.

```lean
namespace ControlsExamples.RebindChords
open Gamelib Gamelib.Keymap

def space : Chord String := { trigger := "Space" }
def plain : Chord String := { space with forbidden := ["Shift"] }
def shifted : Chord String := { space with required := ["Shift"] }
def r : Chord String := { trigger := "R" }

def moves : List (Slot String (Chord String) String) :=
  [⟨["field"],"dodge",[space,plain]⟩, ⟨["field"],"roll",[shifted,r]⟩]
def dodge : Request (Chord String) := ⟨0,space,2⟩
def roll : Request (Chord String) := ⟨1,shifted,5⟩

#guard Chord.rebind moves [] [dodge,roll] ==
  .assigned [⟨["field"],plain,"dodge"⟩,⟨["field"],shifted,"roll"⟩] [dodge] 2
#guard Chord.rebind moves [dodge] [roll] ==
  .assigned [⟨["field"],space,"dodge"⟩,⟨["field"],r,"roll"⟩] [roll] 5
#guard Chord.rebind moves [dodge,roll] [] == .impossible
end ControlsExamples.RebindChords
```

Pass locks first and preferences second. Changing dodge costs two, so the first assignment keeps roll. Locking dodge forces the change that costs five. Locking both leaves no solution.

Requests use zero-based slot indices and match the exact chord declaration, including list order and duplicate keys. An out-of-range index gives `.invalidRow`. `Chord.rows` drops choices that no fresh press can trigger, preserving each slot even if it runs out of choices.

`Chord.rebind_sound` proves minimum cost among assignments that satisfy the locks. `Chord.rebind_resolves` guarantees a playable chord for each slot and the correct action for any matching input in each listed context. The search can take exponential time as slots and preferences grow.

# Rebind controls across contexts
%%%
tag := "controls-rebind-controls-across-contexts"
%%%

A game can share a button between jump and menu confirmation because the two actions run in different contexts. Pause needs one button that works in both. Give each required control a `Keymap.Slot` with its contexts, action and allowed keys. For a second binding to the same action, add another slot.

Import `Gamelib.Interaction.Rebinding`.

```lean
namespace ControlsExamples.RebindControlsAcrossContexts
open Gamelib Gamelib.Keymap

def controls : List (Slot String String String) := [
  ⟨["play"], "jump", ["A", "B"]⟩,
  ⟨["menu"], "confirm", ["A", "B"]⟩,
  ⟨["play", "menu"], "pause", ["A", "B"]⟩]

def saved : List (Entry String String String) := [
  ⟨["play"], "A", "jump"⟩,
  ⟨["menu"], "A", "confirm"⟩,
  ⟨["play", "menu"], "B", "pause"⟩]

#guard conflicts saved == []
#guard missing controls (binding saved) == []

def keepKeys : List (Request String) :=
  [⟨0, "A", 1⟩, ⟨1, "A", 2⟩, ⟨2, "B", 1⟩]

private def checkResult1 : Bool :=
  match rebind controls [⟨2, "A", 0⟩] keepKeys with
    | .assigned entries displaced cost =>
      let input := binding entries
      input.resolve "play" "B" == some "jump" &&
        input.resolve "menu" "B" == some "confirm" &&
        input.resolve "menu" "A" == some "pause" &&
        displaced == keepKeys && cost == 4
    | _ => false
#guard checkResult1
end ControlsExamples.RebindControlsAcrossContexts
```

Each request names a zero-based slot, key and weight. The lock moves pause to A. Jump and confirm must both move to B. Locks ignore weight. Each displaced preference adds its weight to the total. Use equal weights and one preference per saved slot to minimize the number of changes. An out-of-range request gives `.invalidRow`. An empty choice list or incompatible locks give `.impossible`.

For imported settings, `conflicts` lists ambiguous context and key pairs. Use `owners` to see the entries involved. `binding` returns no action for an unbound or ambiguous key. `missing` checks any `Binding` for slots that lack a single working key across all listed contexts. Include a context for each combination of screens that can handle input together. Keys can represent complete chords if the caller supplies a type with equality for those chords.

`rebind_sound` proves minimum penalty among assignments that satisfy all locks. `rebind_resolves` proves that each required slot gets a working key in every listed context. The solver searches combinations of keys and can take exponential time when many slots compete for the same controls.

# Reduce the number of physical controls
%%%
tag := "controls-reduce-the-number-of-physical-controls"
%%%

A player can reach Tab and Escape separately or use a shared switch. The switch opens the menu during play and closes it while the menu is visible. Each key costs one unit regardless of how many contexts use it.

Import `Gamelib.Interaction.Keymap`.

```lean
namespace ControlsExamples.ReduceTheNumberOfPhysicalControls
open Gamelib Gamelib.Keymap

def menu : Gamelib.System Bool String String where
  initial := false
  step visible action :=
    if action == (if visible then "close" else "open") then some ⟨!visible,[action]⟩ else none

def controls : List (Slot Bool String String) :=
  [⟨[false],"open",["Tab","Switch"]⟩,⟨[true],"close",["Esc","Switch"]⟩]

def available := ["Tab","Esc","Switch"]

private def checkResult1 : Bool :=
  match compact controls [] available (fun _ => 1) with
    | some (entries,keys,total) =>
      keys == ["Switch"] && total == 1 &&
        (Binding.direct.remap (binding entries) menu id keys ["open","close"]).toOption ==
          some ["Switch","Switch"]
    | none => false
#guard checkResult1

#guard (compact controls [] available (fun k => if k == "Switch" then 3 else 1)).map Prod.snd ==
  some (["Tab","Esc"],2)
#guard (compact controls [⟨0,"Tab",1⟩] ["Switch"] (fun _ => 1)).isNone
end ControlsExamples.ReduceTheNumberOfPhysicalControls
```

Pass the controls the player can reach as `available`. For a weighted layout, give less accessible keys higher costs. The result contains the entries, the distinct keys they use in availability order and the total cost. Repeating a key in the input does not increase its cost. A missing choice, an invalid lock or a conflict that prevents filling all slots gives `none`.

`compact_spec` proves minimum cost under the supplied locks. With unit costs, `compact_fewest` proves minimum key count. The search ignores keys outside the slot choices and can take exponential time in the remaining keys and slots.

`compact_resolves` proves that each slot has one allowed key that works across all its contexts. `compact_covers` extends this guarantee to every enabled action if the slots cover all reachable game states. The check treats each key as a single input. It does not measure the effort of repeated presses or simultaneous holds.

# Replay the same actions after rebinding
%%%
tag := "controls-replay-the-same-actions-after-rebinding"
%%%

Use `Binding.remap` to migrate a recorded input sequence between devices or control layouts. Supply a function that reads the current input context from the game state. The converter checks the source input and the game step, then chooses the first target key that triggers the same action. The context can change after every input.

Here the controller uses A to open and close a menu. The keyboard uses separate keys. The game state also serves as the input context, so the context function is `id`.

Import `Gamelib.Interaction.Remap`.

```lean
namespace ControlsExamples.ReplayTheSameActionsAfterRebinding
open Gamelib

def menu : Gamelib.System Bool String String where
  initial := false
  step visible action :=
    if action == (if visible then "close" else "open") then
      some ⟨!visible, [action]⟩
    else none

def pad : Binding Bool String String :=
  ⟨fun visible key =>
    if key == "A" then some (if visible then "close" else "open") else none⟩

def keyboard : Binding Bool String String :=
  ⟨fun visible key => match visible, key with
    | false, "Tab" => some "open"
    | true, "Esc" => some "close"
    | _, _ => none⟩

#guard (pad.remap keyboard menu id ["Tab", "Esc"] ["A", "A"]).toOption ==
  some ["Tab", "Esc"]

private def checkResult1 : Bool :=
  match pad.remap keyboard menu id ["Tab"] ["A", "A"] with
    | .error (.unavailable 2 true "close") => true
    | _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match (keyboard.controller menu id).replay ["Tab", "Esc"] with
    | some out => !out.state && out.signals == ["open", "close"]
    | none => false
#guard checkResult2
end ControlsExamples.ReplayTheSameActionsAfterRebinding
```

Import `Gamelib.Interaction.Keymap` to combine the converter with `Keymap.binding` and `Keymap.rebind_covers`. For a recorded action sequence, use `Binding.direct` as the source. Each input must represent one action. Represent a chord as a single input if the game resolves it in one step.

Failures include the one-based input index and the state before that input. `.unmapped` identifies an unresolved source key. `.disabled` means the game rejected the source action. `.unavailable` means no listed target key triggers that action in the current context.

`Binding.remap_iff` proves that conversion succeeds exactly when a sequence over the supplied keys can replay the same actions. `Binding.remap_replay` proves that both controllers produce the same final state and ordered signals. If every enabled action at every reachable state has a declared slot in its context, `Keymap.rebind_covers` and `Binding.remap_of_covers` guarantee the conversion. After a successful rebind, they convert every accepted recording. Supply `entries.map Keymap.Entry.key` as the target keys.

# Minimize effort across a replay
%%%
tag := "controls-minimize-effort-across-a-replay"
%%%

A player can advance dialogue with B or C and confirm only with A. Repeated presses of the same button are forbidden. Choose the cheaper sequence for the entire recording.

Import `Gamelib.Interaction.Remap`.

```lean
namespace ControlsExamples.MinimizeEffortAcrossAReplay
open Gamelib

def dialogue : Gamelib.System Unit String String :=
  ⟨(), fun _ action => some ⟨(),[action]⟩⟩
def buttons : Binding Unit String String :=
  ⟨fun _ key => match key with
    | "A" => some "confirm"
    | "B" | "C" => some "advance"
    | _ => none⟩

def effort (previous : Option String) (key : String) : Option Nat :=
  match previous with
  | none => some (if key == "C" then 2 else 1)
  | some prior => if prior == key then none else some (if prior == "B" then 5 else 1)

def translate := Binding.direct.remapCheapest buttons dialogue id ["A","B","C"] effort
#guard translate ["advance","confirm"] == some (["C","A"],3)
#guard translate ["confirm","confirm"] == none
#guard translate [] == some ([],0)
end ControlsExamples.MinimizeEffortAcrossAReplay
```

The first press costs 1 on B and 2 on C. Moving to A costs 5 from B and 1 from C. The minimum total is 3. A previous key of `none` marks the first press. Returning `none` from the cost function forbids that press. Here the player cannot confirm twice in a row.

`remapCheapest_spec` proves minimum cost among recordings over the supplied keys that execute the same actions in the same states. `remapCheapest_replay` proves equal final states and ordered signals. When translation fails, run `remap` to check for a rejected action or missing key. If ordinary translation succeeds, the cost function has ruled out every translation.

The cost function sees only the previous and current target keys. It cannot measure hold duration or cumulative fatigue. For a recording of length `n` and `k` target keys, the algorithm compares at most `k²` adjacent choices per step. It stores the best continuation for each choice and favors earlier keys on ties. `Assignment.cheapestPath` applies the same search to arbitrary rows of choices.

# Find actions blocked by input restrictions
%%%
tag := "controls-find-actions-blocked-by-input-restrictions"
%%%

Two buttons advance dialogue, but only one confirms. A player who cannot press the same button twice in a row can keep advancing by alternating buttons. Two consecutive confirmations expose a gap.

Import `Gamelib.Interaction.Policy`.

```lean
namespace ControlsExamples.FindActionsBlockedByInputRestrictions
open Gamelib

def dialogue : Gamelib.System Unit String Unit :=
  ⟨(),fun _ _ => some ⟨(),[]⟩⟩

def buttons : Binding Unit String String :=
  ⟨fun _ k => match k with
    | "A" | "B" => some "advance"
    | "C" => some "confirm"
    | _ => none⟩

def press (previous : Option String) (key : String) : Option Nat :=
  if previous == some key then none else some 1

def search (policy : Gamelib.System (Option String) String Empty) :=
  Binding.direct.findPolicyGap buttons dialogue id ["A","B","C"] policy

#guard search (Binding.transitionPolicy press) ["advance"] 3 == .unreachable
#guard search (Binding.transitionPolicy press) ["advance","confirm"] 2 ==
  .found ["confirm","confirm"]
#guard Binding.direct.findPolicyGap buttons dialogue id ["A","B","C"]
  (Binding.effortPolicy press 2) ["advance"] 3 == .found ["advance","advance","advance"]
end ControlsExamples.FindActionsBlockedByInputRestrictions
```

`transitionPolicy` checks whether each press is allowed. `effortPolicy` also charges the first press and every transition against an inclusive total budget. `canFollow_transitions` and `canFollow_effort` connect these checks to {ref "controls-minimize-effort-across-a-replay"}[minimum-cost conversion].

For other restrictions, supply a `System` whose state records the necessary input history and whose step rejects a forbidden key. Policy signals do not affect the game. The search tracks every policy state reachable by translating the prefix. It discards a source input if the game rejects it. Many possible policy states can make this search expensive.

`findPolicyGap_sound` proves that a found path is a shortest accepted source recording with no permitted translation. A cutoff rules out gaps through the supplied depth. An invalid certificate leaves the question open. With `.unreachable`, `replay_of_no_policy_gap` guarantees a translation for every accepted recording over the supplied inputs. Different recordings may need different translations of a shared prefix. This guarantee assumes the full recording is available when choosing keys.

# Choose controls during live play
%%%
tag := "controls-choose-controls-during-live-play"
%%%

A recording can have several translations. During live play the controller must choose a key before it sees the next action. Use `Binding.live` to build a response game over pairs of game and input policy states.

Here A and B both advance a line. A leaves the switch interface locked, so a later confirmation could fail. B leaves both actions available.

Import `Gamelib.Interaction.Policy`.

```lean
namespace ControlsExamples.ChooseControlsDuringLivePlay
open Gamelib

def dialogue : Gamelib.System Unit String Unit :=
  ⟨(),fun _ _ => some ⟨(),[]⟩⟩

def buttons : Binding Unit String String :=
  ⟨fun _ k => match k with
    | "A" | "B" => some "advance"
    | "C" => some "confirm"
    | _ => none⟩

def controls : Gamelib.System Bool String Unit :=
  ⟨false, fun locked key => if locked then none else some ⟨key == "A",[]⟩⟩

def live := Binding.direct.live buttons dialogue id ["A","B","C"] controls ["advance","confirm"]
def start := (dialogue.initial,controls.initial)

private def checkResult1 : Bool :=
  match live.synthesize start 0 with
    | .ready region =>
      live.reply region start "advance" == some ("B",start) &&
      live.respond region start ["advance","confirm"] == some (["B","C"],start)
    | _ => false
#guard checkResult1

-- You can also supply a state list directly.
def states := [((),false),((),true)]
def safe := live.region states

#guard live.closed states
#guard safe == [((),false)]
#guard live.reply safe ((),false) "advance" == some ("B",((),false))
#guard live.respond safe ((),false) ["advance","confirm"] == some (["B","C"],((),false))
end ControlsExamples.ChooseControlsDuringLivePlay
```

Run `synthesize` once from the initial state pair. Its limit counts input and response rounds. At depth zero this example already has a solution. Both B and C return to the initial state, so the controller can avoid the unexplored locked state indefinitely.

:::table +header
*
  * Result
  * What the search established
*
  * `.ready region`
  * Every listed, enabled input has a response that stays inside the region. The guarantee holds for recordings of any length.
*
  * `.impossible`
  * No safe invariant contains the initial state, even allowing every valid transition to an unexplored state.
*
  * `.cutoff`
  * Success depends on whether responses can continue outside the explored states. Increase the limit to investigate.
:::

`ResponseGame.synthesize_spec` proves these cases. `cutoff_not_closed` proves that a cutoff requires a transition outside the explored states. `Binding.synthesized_replay` connects a ready region to the original game and policy. Each search round considers every listed input and target key, so a large control set can be expensive.

For a ready result, pass the region, current pair and current input to `reply`. Use the returned key and retain the returned pair for the next call. The first key in list order that keeps the pair in the region wins. An unlisted input, a disabled action or a state outside the region gives `none`.

If you already have a list of states, compute `region` directly and check that the initial pair belongs to it. `ResponseGame.region_safe` proves that each listed, enabled input has a response in the region. States with no enabled inputs qualify automatically. `mem_region_iff` proves that the region contains every safe subset of the supplied states. If the initial pair is absent from the region, check that it was included in the supplied states and that `closed` passes on that list. Under those conditions `closed_region_iff` rules out any safe invariant containing the initial pair. With an incomplete list, a missing successor can hide a valid response.

`Binding.live_replay` proves that the responses preserve the source actions, final game state and ordered signals while obeying the policy. `ResponseGame.respond_append` proves that appending inputs cannot change the keys already chosen. These guarantees cover the listed source inputs. They assume the controller knows the current game and policy states.

# Explain why live controls fail
%%%
tag := "controls-explain-why-live-controls-fail"
%%%

A player must choose the left or right branch before seeing the next prompt. Each choice prepares only one follow-up. A fixed recording tells the player which branch to prepare. A live controller must handle either prompt.

Import `Gamelib.Verification.Response`.

```lean
namespace ControlsExamples.ExplainWhyLiveControlsFail
open Gamelib

inductive Screen where
  | start | left | right
  deriving DecidableEq, Hashable

def prompts : ResponseGame Screen String Bool where
  inputs := ["prepare","left","right"]
  keys := [false,true]
  enabled s i := if s == .start then i == "prepare" else i != "prepare"
  step s i k :=
    match s, i with
    | .start, "prepare" => some (if k then .right else .left)
    | .left, "left" | .right, "right" => some .start
    | _, _ => none

#guard prompts.synthesize .start 0 == .cutoff
#guard prompts.synthesize .start 1 == .impossible

def table := prompts.challenges (prompts.explored .start 1)
def challenge (s : Screen) :=
  (table.find? (·.state == s)).map fun c => (c.input,c.rounds)

#guard challenge .start == some ("prepare",2)
#guard challenge .left == some ("right",1)
#guard challenge .right == some ("left",1)
end ControlsExamples.ExplainWhyLiveControlsFail
```

Read the row for the initial state and supply its input. After a legal response, look up the row for the successor state. Preparing left leaves the controller unable to answer right. Preparing right leaves it unable to answer left. The failing input sequence depends on the response.

`challenges_spec` proves that every row names an enabled input and every legal response leads to a row with a strictly smaller positive round count. A row with count one has no legal response. The count bounds the rounds through the unanswered input. It can exceed the exploration depth, which counts successful transitions.

Use the same initial state and depth for `synthesize` and `explored`. By `impossible_iff`, the initial state appears in this table exactly when synthesis reports `.impossible`. An unexamined successor never counts as a failure. For a game built with `Binding.live`, use the game and policy state pair as the lookup key.

# Find an action lost after rebinding
%%%
tag := "controls-find-an-action-lost-after-rebinding"
%%%

Use `Binding.findGap` to find a shortest accepted recording that a second control layout cannot reproduce. Supply the target keys first, then the source inputs and a limit that includes the failing input.

This keyboard can open a menu with Tab. The target key list omits Esc, so the player can enter the menu and lose the ability to close it.

Import `Gamelib.Interaction.Keymap`.

```lean
namespace ControlsExamples.FindAnActionLostAfterRebinding
open Gamelib

def menu : Gamelib.System Bool String String where
  initial := false
  step visible action :=
    if action == (if visible then "close" else "open") then
      some ⟨!visible, [action]⟩
    else none

def pad : Binding Bool String String :=
  Keymap.binding [⟨[false], "A", "open"⟩, ⟨[true], "A", "close"⟩]

def keyboard : Binding Bool String String :=
  Keymap.binding [⟨[false], "Tab", "open"⟩, ⟨[true], "Esc", "close"⟩]

#guard pad.findGap keyboard menu id ["Tab"] ["A"] 1 == .cutoff
private def checkResult1 : Bool :=
  match pad.findGap keyboard menu id ["Tab"] ["A"] 2 with
    | .found path =>
      match pad.remap keyboard menu id ["Tab"] path with
      | .error (.unavailable 2 true "close") => path == ["A", "A"]
      | _ => false
    | _ => false
#guard checkResult1

#guard Binding.direct.findGap keyboard menu id ["Tab", "Esc"] ["open", "close"] 2 ==
  .unreachable
end ControlsExamples.FindAnActionLostAfterRebinding
```

`findGap_sound` proves that a found path is shortest among accepted source recordings that fail conversion. `findGap_found` proves that the entire setup converts successfully and the last input produces `.unavailable`. The search ignores inputs the source controller rejects.

A `.cutoff` rules out failures through the limit. An `.unreachable` result rules them out at every length over the supplied source inputs. An `.invalidCertificate` gives no guarantee. A source device can already lack a required action. To check the game itself, use `Binding.direct` with all enabled actions. Under that coverage assumption, `findGap_covers` turns `.unreachable` into a proof of `Binding.Covers` for the target keys.
