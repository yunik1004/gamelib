import VersoManual
import Gamelib.Core.Grouping
import Gamelib.Core.Grouping.Hashed
import Gamelib.Core.Grouping.Memo
import Gamelib.Presentation.Localization
import Gamelib.Presentation.Wrapping
import Gamelib.Time.Runs.Enclosure
import Gamelib.Verification.Dialogue
import Gamelib.Verification.DialogueEndings
import Gamelib.Verification.DialogueReward
import Gamelib.Verification.DialogueText

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Dialogue, localization and captions" =>
%%%
tag := "text"
%%%

* Dialogue: {ref "text-check-branching-dialogue"}[check the branches], {ref "text-check-whether-every-conversation-ends"}[their ends] and {ref "text-audit-grant"}[quest rewards].
* {ref "text-translations-and-layout"}[Translations and layout] covers missing translations, formats and text boxes.
* {ref "text-caption-timing-and-space"}[Caption timing and space] covers reading time, fades, panels and contrast.

# Check branching dialogue
%%%
tag := "text-check-branching-dialogue"
%%%

A script maps each node to a spoken line, a menu or an ending. Use a finite node type and an exhaustive pattern match to give every destination a page. The script below tracks whether the player has a pass. The clerk offers the pass once. A second visit to the same menu lets the player return it and leave.

Import `Gamelib.Verification.Dialogue`.

```lean
namespace TextExamples.CheckBranchingDialogue
open Gamelib Gamelib.Dialogue

inductive Scene where
  | greeting | desk | departure
  deriving DecidableEq, Hashable

inductive Answer where
  | request | returnPass
  deriving DecidableEq

inductive Speaker where
  | clerk

inductive Message where
  | welcome | prompt | ask | giveBack | farewell
  deriving DecidableEq

inductive Signal where
  | issued | returned
  deriving DecidableEq

def request : Reply Scene Bool Answer Message Signal :=
  ⟨.request, .ask, .desk,
    [Effect.require (!·), Effect.update (fun _ => true), Effect.emit .issued]⟩

def giveBack : Reply Scene Bool Answer Message Signal :=
  ⟨.returnPass, .giveBack, .departure,
    [Effect.require id, Effect.update (fun _ => false), Effect.emit .returned]⟩

def visit (rows : List (Reply Scene Bool Answer Message Signal)) :
    Script Scene Bool Answer Speaker Message Unit Signal where
  start := .greeting
  initial := false
  page
    | .greeting => .line .clerk .welcome .desk
    | .desk => .menu .clerk .prompt rows
    | .departure => .ending .clerk .farewell ()

def script := visit [request, giveBack]
def answers := [Answer.request, .returnPass]
def path := [Input.advance, .choose Answer.request, .choose .returnPass]

#guard script.keys .desk == [.prompt, .ask, .giveBack]
#guard script.choices (.desk, false) == [(.request, .ask)]
#guard script.choices (.desk, true) == [(.returnPass, .giveBack)]
#guard (script.system.replay path).map (·.signals) == some [.issued, .returned]
#guard script.audit answers 4 == .unreachable
#guard (visit [request]).audit answers 2 == .found [.advance, .choose .request]
#guard (visit [request]).problem? answers (.desk, true) == some .empty
#guard script.audit [.request] 4 == .found [.advance, .choose .request]
end TextExamples.CheckBranchingDialogue
```

Use `script.line` for the speaker and message key. `keys` includes every reply label on that page, even if its guard fails. `choices` returns only the visible input and label pairs in declaration order. A failed effect hides the reply and discards all state changes and signals from its batch. Replaying the selection applies the same effects to the current state.

`audit` counts each advance or choice as one input. The search distinguishes visits by node and game state. The last two searches reach the same menu with the pass in hand. Removing the return reply leaves the menu empty. Omitting its input from the audit list gives `.unlisted .returnPass`. A menu with multiple visible replies for one input gives `.duplicate` and rejects that input. Mutually exclusive replies may share an input.

- `.found path` gives a shortest playable path to a problem. Replay it and call `problem?` on the resulting state.
- `.cutoff` excludes problems through the supplied depth. Depth zero includes the opening page.
- `.unreachable` excludes menu problems in every reachable state. A valid menu can still lead into a loop. Check a specific ending with {ref "planning-find-a-reachable-goal"}[route search].
- `.invalidCertificate` gives no guarantee.

`Script.audit_spec` covers all playable inputs. If the supplied list misses an input, the search can report the menu where that input first becomes available. `Script.audit_unreachable` gives the corresponding guarantee for a reachable state.

# Find a missing or repeated quest reward
%%%
tag := "text-audit-grant"
%%%

When enabled, both replies lead to the same ending with identical game state. The clerk hands out a pass on the first branch. Change the effects on the second branch to test a missing grant, a duplicate and a corrected script.

Import `Gamelib.Verification.DialogueReward`.

```lean
namespace TextExamples.Grant
open Gamelib Gamelib.Dialogue

def script (other : List (Effect Unit String)) :
    Script Bool Unit Bool Unit String Unit String where
  start := false
  initial := ()
  page
    | false => .menu () "desk"
        [⟨false,"collect",true,[.emit "pass"]⟩,⟨true,"express",true,other⟩]
    | true => .ending () "exit" ()

def actions := [false,true]
def grant (event : String) := event == "pass"
def required (_ _ : Unit) := true
def audit ops := (script ops).auditReward actions grant required 2
def inspect ops := (script ops).inspectReward actions grant required [.choose true]

#guard audit [] == .found [.choose true]
#guard (inspect []).diagnostic == some .missing
#guard (inspect [.emit "pass",.emit "pass"]).diagnostic == some .duplicate
#guard audit [.emit "pass"] == .unreachable
#guard inspect [.emit "pass"] == .passed ((true,()),1)
#guard inspect [.require (fun _ => false)] == .rejected 0 ((false,()),0) (.choose true)
end TextExamples.Grant
```

Use `inspectReward` to check a recorded path. It stops on an opening fault, a rejected input or the first accepted input that causes a fault. Input indices start at zero. Match the report to distinguish rejection from success. Both give `none` through `diagnostic`. The state includes the grant count capped at two. Use `rewardIssue?` on a successful replay if only its final page and accumulated signals matter.

The search keeps separate counts for zero, one and multiple grants at each page and state. A second grant fails even before an ending. Only endings selected by `required` need a grant. Menu errors take priority. A cutoff covers the supplied input depth. Check {ref "text-check-whether-every-conversation-ends"}[termination] separately.

# Check whether every conversation ends
%%%
tag := "text-check-whether-every-conversation-ends"
%%%

A dialogue can offer an exit from every state and still let the player repeat a question forever. Use `Script.completion` to distinguish that case from a branch that loses all access to an ending.

Import `Gamelib.Verification.DialogueEndings`.

```lean
namespace TextExamples.CheckWhetherEveryConversationEnds
open Gamelib.Dialogue

inductive Place where
  | lobby | desk | outside
  deriving DecidableEq, Hashable

inductive ReplyId where
  | ask | leave
  deriving DecidableEq

def visit (afterQuestion exit : Place) :
    Script Place Unit ReplyId Unit Nat Unit Unit where
  start := .lobby
  initial := ()
  page
    | .lobby => .line () 0 .desk
    | .desk => .menu () 1 [
        ⟨.ask, 2, afterQuestion, []⟩, ⟨.leave, 3, exit, []⟩]
    | .outside => .ending () 4 ()

def answers := [ReplyId.ask, .leave]
#guard (visit .desk .outside).completion answers 3 ==
  .loop [.advance] [.choose .ask] [.choose .leave]
#guard (visit .desk .desk).completion answers 3 == .trapped []
#guard (visit .outside .outside).completion answers 3 ==
  .bounded [.advance, .choose .ask] [.advance, .choose .ask]
end TextExamples.CheckWhetherEveryConversationEnds
```

In the first script the player can ask any number of times, then leave. In the second, even the opening page has no route to an ending. The empty path identifies that starting state. The third script always ends after two inputs.

:::table +header
*
  * Result
  * What the check establishes
*
  * `.menu path`
  * Replay the path and call `problem?` to diagnose the menu before checking endings.
*
  * `.trapped path`
  * After this path, no playable continuation reaches an ending.
*
  * `.loop setup cycle escape`
  * Every reachable state has an exit. After setup the nonempty cycle returns to the same page and game state. Repeat it any number of times before taking the escape.
*
  * `.bounded shortest longest`
  * Both paths reach endings. Every playable prefix can finish. No path exceeds the longest length, and every path of that length ends.
*
  * `.cutoff`
  * The search needs more depth to classify the conversation.
*
  * `.invalidCertificate`
  * The result failed validation. Draw no conclusion about termination.
:::

The limit bounds the depth needed to discover states. A shortcut can make this smaller than the longest playable conversation. The check counts successful inputs, including line advances. It assumes the player continues to supply inputs. It treats all declared endings as goals.

`Script.completion_spec` proves the result guarantees. `Script.loop_ends` proves that replaying the setup, any finite number of cycles and then the escape reaches an ending. Returning to the same page with different game state does not by itself form a cycle.

# Find the choice that closes a route
%%%
tag := "text-find-the-choice-that-closes-a-route"
%%%

Use `Script.endingAccess` to select endings by result and final state. Here the player can leave the archive with or without a copy. Both replies lead to the same page.

Import `Gamelib.Verification.DialogueEndings`.

```lean
namespace TextExamples.FindTheChoiceThatClosesARoute
open Gamelib Gamelib.Dialogue

inductive ReplyId where
  | leave | copy
  deriving DecidableEq

def archive : Script Nat Bool ReplyId Unit Nat Nat Unit where
  start := 0
  initial := false
  page
    | 0 => .line () 10 1
    | 1 => .menu () 11 [
        ⟨.leave, 12, 2, []⟩,
        ⟨.copy, 13, 2, [Effect.update (fun _ => true)]⟩]
    | _ => .ending () 14 7

def replies := [ReplyId.leave, .copy]
#guard archive.endingAccess replies (fun r copied => r == 7 && copied) 2 ==
  .lost [.advance, .choose .leave] [.choose .copy]
#guard archive.endingAccess replies (fun r _ => r == 7) 2 ==
  .available [.advance, .choose .leave]
#guard archive.endingAccess replies (fun r _ => r == 8) 2 == .impossible

def examples : List (Bool × List (Input ReplyId)) :=
  [(false,[.advance,.choose .leave]), (true,[.advance,.choose .copy])]
#guard archive.auditEndings replies (fun _ copied => copied) examples 2 == .verified
#guard archive.auditEndings replies (fun _ copied => copied) (examples.take 1) 2 ==
  .counterexample [.advance,.choose .copy]
#guard archive.endingId? (fun _ copied => copied) [.advance,.choose .copy] == some true
end TextExamples.FindTheChoiceThatClosesARoute
```

Use {name}`Gamelib.Dialogue.Script.auditEndings` to check a list of ending IDs.
Give one path per ID. Both examples end on page 2. The copy flag makes
their IDs different. Remove the second example and the search returns
the missing route. Use {name}`Gamelib.Dialogue.Script.endingId?` to read
its ID. An invalid or unfinished path gives `none`.

Only `.verified` confirms the list. {name}`Gamelib.Dialogue.Script.auditEndings_verified`
proves that each listed path gives the stated ID and every reachable
ending has a listed ID. A conversation can still loop or get stuck.

For `.lost path alternative`, replay `path.dropLast` and then `alternative`. This gives a shortest way to reach an accepted ending from the last decision. Taking the final input of `path` instead rules out every accepted ending, even if another ending remains possible.

`.available shortest` gives a shortest route from the opening and guarantees a route from every reachable state. The player can still loop. `.impossible` rules out every route from the opening. As with `completion`, handle `.menu`, `.cutoff` and `.invalidCertificate` before drawing conclusions about endings.

`Script.endingAccess_spec` proves these guarantees for every playable input sequence. `Script.lost_alternative` proves that replaying the replacement from the opening succeeds and that no extension of the original path succeeds. The depth limit applies to discovery from the opening. A route from the last decision can take more inputs if a shortcut reaches later pages from the opening.

# Find a missing translation during play
%%%
tag := "text-find-a-missing-translation-during-play"
%%%

Use `Script.auditText` to find the shortest input sequence that exposes a menu or text error. This script has a French prompt and ending, but the French label for the only reply is missing.

Import `Gamelib.Verification.DialogueText`.

```lean
namespace TextExamples.FindAMissingTranslationDuringPlay
open Gamelib Gamelib.Dialogue

def tour : Script Nat Unit Unit Unit Nat Unit Unit where
  start := 0
  initial := ()
  page
    | 0 => .line () 0 1
    | 1 => .menu () 1 [⟨(),2,2,[]⟩]
    | _ => .ending () 3 ()

def messages : Localization String Nat Unit where
  locales := ["en","fr"]
  keys := [0,1,2,3]
  parameters _ := []
  entries := [
    (("en",0),[.literal "Welcome"]), (("fr",0),[.literal "Bienvenue"]),
    (("en",1),[.literal "Ready?"]), (("fr",1),[.literal "Prêt ?"]),
    (("en",2),[.literal "Go"]),
    (("en",3),[.literal "Done"]), (("fr",3),[.literal "Terminé"])]

def screen : TextPlan Nat Unit Unit String Nat Unit where
  catalog := messages.prepare
  locales := messages.locales
  value _ _ _ _ := none
  measure _ _ _ := String.length
  limit _ _ row := if row.action.isSome then 8 else 16

#guard tour.auditText [()] screen 2 == .found [.advance]
#guard ((tour.system.replay [.advance]).bind fun out =>
  tour.textIssue? [()] screen out.state) ==
    some (.display "fr" ⟨some (),2⟩ .missing)

def fixed := {messages with entries := (("fr",2),[.literal "Aller"]) :: messages.entries}
#guard tour.auditText [()] {screen with catalog := fixed.prepare} 2 == .unreachable
end TextExamples.FindAMissingTranslationDuringPlay
```

`TextPlan` supplies slot values, a metric and a limit for each state, locale and row. The example counts characters. Supply a font measurement for pixel limits. The line uses `action := none`. Reply labels use the state before the player chooses a reply. The audit checks menu errors first at each state, then checks each requested locale in list order, starting with the line. An empty locale list gives `.noLocales`.

`auditText_spec` proves that a found path is shortest. A cutoff excludes errors through the given depth. An invalid certificate gives no guarantee. After an exhaustive search returns `.unreachable`, `auditText_render` proves that each visible row renders nonblank and fits its budget on every playable visit. `textIssue_display` ties each reported error to a visible row and its render result.

Use `Localization.issues` separately for undeclared entries and missing translations on hidden or unreachable branches. For other state checks, `Script.auditWhere_spec` extends the same shortest-path guarantee to a predicate that flags every menu error.

# Check for indistinguishable replies
%%%
tag := "text-check-for-indistinguishable-replies"
%%%

Two replies can fit the display and still look alike. Use `auditLabels` when players rely on the text to distinguish choices. Supply a comparison function for each locale. Here the menu draws every label in uppercase, so the player sees two buttons marked “READ”.

Import `Gamelib.Verification.DialogueText`.

```lean
namespace TextExamples.CheckForIndistinguishableReplies
open Gamelib Gamelib.Dialogue

def library : Script Bool Unit Bool Unit Nat Unit Unit where
  start := false
  initial := ()
  page
    | false => .menu () 0 [⟨false,1,true,[]⟩, ⟨true,2,true,[]⟩]
    | true => .ending () 3 ()

def copy : Localization String Nat Unit where
  locales := ["en"]
  keys := [0,1,2,3]
  parameters _ := []
  entries := [
    (("en",0),[.literal "Choose a book"]),
    (("en",1),[.literal "Read"]),
    (("en",2),[.literal "READ"]),
    (("en",3),[.literal "Opening book"])]

def screen : TextPlan Bool Unit Bool String Nat Unit where
  catalog := copy.prepare
  locales := copy.locales
  value _ _ _ _ := none
  measure _ _ _ := String.length
  limit _ _ _ := 20

def upper (_ : String) := String.toUpper
#guard library.auditText [false,true] screen 1 == .unreachable
#guard library.auditLabels [false,true] screen upper 1 == .found []
#guard library.labelIssue? [false,true] screen upper (false,()) ==
  some (.conflict "en" ⟨false,1,"Read"⟩ ⟨true,2,"READ"⟩)
end TextExamples.CheckForIndistinguishableReplies
```

The check compares visible replies after slot substitution. It excludes the prompt and compares each locale separately. Pass `fun _ text => text` for exact equality. The comparison function affects equality alone. If capitalization changes the width, apply it inside `TextPlan.measure` too.

At each state, menu and rendering errors take priority. `labelIssue_conflict` proves that the two reported labels belong to different inputs and compare equal. `auditLabels_spec` gives the shortest path guarantee. After `.unreachable`, `auditLabels_visible` proves every visible reply has a label in each requested locale. `auditLabels_unique` proves that equal labels identify the same input on every playable visit.

`labelIssue_conflict_iff` gives the priority rule. All text checks must pass. The first locale with an ambiguous reply takes priority, even if another locale has a conflict earlier in the menu. Within that locale, the check stops at the first reply whose normalized label already identifies a different action.

The label check uses `keyConflict?` with the normalized text as the key and the action as the value. It keeps the first original label for each key.

## Apply scene labels before menu defaults
%%%
tag := "text-first-label-per-key"
%%%

The shop changes the confirm prompt to “Buy” and hides the help prompt. Put the scene overrides before the default rows. Keep an explicit omission distinct from an unknown key.

Import `Gamelib.Core.Grouping.Memo`.

```lean
namespace TextExamples.SceneLabels
open Gamelib

def shop : List (String × Option String) :=
  [("confirm",some "Buy"),("help",none)]

def defaults : List (String × Option String) :=
  [("confirm",some "Select"),("help",some "Help"),("back",some "Back")]

def labels := firstByKey Prod.fst Prod.snd (shop ++ defaults)

#guard labels["confirm"]? == some (some "Buy")
#guard labels["help"]? == some none
#guard labels["back"]? == some (some "Back")
#guard labels["exit"]? == none
end TextExamples.SceneLabels
```

Build the table once and reuse it for each prompt. With lawful key equality, `firstByKey_eq` proves that each lookup returns the value of the first matching row. Use {ref "text-first-key-conflict"}[a conflict check] when different values for the same key indicate an error.

## Group subtitle lines by speaker
%%%
tag := "text-group-lines-by-speaker"
%%%

A dialogue log alternates between speakers. Keep every line in delivery order for each speaker, including repeated lines.

Import `Gamelib.Core.Grouping.Hashed`.

```lean
namespace TextExamples.SpeakerLines
open Gamelib

def dialogue := [("Ada","Wait."),("Pip","Here?"),("Ada","Now."),("Ada","Wait.")]
def lines := groupValuesByKey Prod.fst Prod.snd dialogue

#guard lines.getD "Ada" [] == ["Wait.","Now.","Wait."]
#guard lines.getD "Pip" [] == ["Here?"]
#guard lines["Sol"]? == none
end TextExamples.SpeakerLines
```

The first function chooses the key. The second chooses what to store. Pass `id` to keep complete rows. With lawful key equality, `groupValuesByKey_lookup` describes each lookup with an empty default. The result equals the input filtered by key, with the second function applied to the matches.

The hash table preserves order within each group. To visit speakers in order of first appearance, keep a separate list of distinct keys. For keys in sorted order, use `groupByKey` from `Gamelib.Core.Grouping.Ordered`. Hash collisions can slow down lookups.

## Find the first conflicting value for a key
%%%
tag := "text-first-key-conflict"
%%%

Suppose a controls menu assigns two actions to each of two buttons. The first conflict appears when row 2 changes the action for B. Row 3 later changes the action for A. Indices start at zero.

Import `Gamelib.Core.Grouping`.

```lean
namespace TextExamples.FirstConflict
open Gamelib

def bindings : List (String × String) :=
  [("A","Jump"), ("B","Run"), ("B","Back"), ("A","Select")]

#guard keyConflict? Prod.fst Prod.snd bindings ==
  some (("B","Run"), ("B","Back"))
#guard conflictingPairsBy Prod.fst Prod.snd bindings == [(0,3),(1,2)]
#guard !consistentBy Prod.fst Prod.snd bindings

example (extra : List (String × String)) :
    keyConflict? Prod.fst Prod.snd (bindings ++ extra) =
      some (("B","Run"), ("B","Back")) := by
  have hit : keyConflict? Prod.fst Prod.snd bindings =
      some (("B","Run"), ("B","Back")) := by
    rw [keyConflict?_spec]
    decide
  rw [keyConflict?_eq_some_iff] at hit ⊢
  exact hit.append extra

end TextExamples.FirstConflict
```

Use `keyConflict?` to stop at the first disagreement. It stores one row per distinct key. Use `conflictingPairsBy` to list every pair of positions, ordered by the first index and then the second. The first pair in that list can refer to a later disagreement.

`keyConflict?_eq_some_iff` identifies the two rows. Before the second row, every key has a single value. The first row is the earliest occurrence of the second row’s key. Appending bindings preserves this pair. Inserting a row before the disagreement can change it.

`keyConflict?_eq_none_iff` proves the search returns `none` exactly when `consistentBy` succeeds.

# Translations and layout
%%%
tag := "text-translations-and-layout"
%%%

## Show an exact fraction
%%%
tag := "text-show-an-exact-fraction"
%%%

Use `Rat` for rates and probabilities. Its default string representation reduces fractions and omits the denominator for integers.

Import `Gamelib.Presentation.Localization`.

```lean
namespace TextExamples.ShowAnExactFraction
open Gamelib

def chance (rate : Rat) :=
  TextPart.format [.literal "Chance ", .slot ()] (fun _ => toString rate)

#guard chance (2/6) == "Chance 1/3"
#guard chance (7/8) == "Chance 7/8"
#guard chance (3/3) == "Chance 1"
end TextExamples.ShowAnExactFraction
```

## Fit translated dialogue into a text box
%%%
tag := "text-fit-translated-dialogue-into-a-text-box"
%%%

Use `Localizer.substitute` to validate the translation and fill its slots before choosing line breaks. Give `LineWrap.fit` an ordered list of tokens, a test for one complete line and a maximum line count. Each token stays intact.

This example uses single spaces between words and counts code points. The substituted name fits on the first line. A longer name may need its own line.

Import `Gamelib.Presentation.Localization`, `Gamelib.Presentation.Wrapping`.

```lean
namespace TextExamples.FitTranslatedDialogueIntoATextBox
open Gamelib

def prompts : Localization String Nat Unit where
  locales := ["en"]
  keys := [0]
  parameters := fun _ => [()]
  entries := [(("en", 0), [.literal "Welcome ", .slot (), .literal " to camp"])]

def fits (words : List String) := decide ((String.intercalate " " words).length ≤ 12)

private def checkResult1 : Bool :=
  match prompts.prepare.substitute "en" 0 (fun _ => some "Mira") with
    | .error _ => false
    | .ok text =>
      (LineWrap.fit fits (text.splitOn " ") 2).toOption ==
        some [["Welcome", "Mira"], ["to", "camp"]]
#guard checkResult1

private def checkResult2 : Bool :=
  match LineWrap.fit fits ["Welcome", "Alexandra", "to", "camp"] 2 with
    | .error (.overflow 3 2) => true
    | _ => false
#guard checkResult2
end TextExamples.FitTranslatedDialogueIntoATextBox
```

Choose token boundaries for the language and content. For example, keep an icon together with its caption or reject a candidate line that starts with closing punctuation. Supply a font measurement function if the box uses pixel widths. The library does not infer word boundaries or glyph widths.

`LineWrap.wrap` minimizes the line count and prefers longer first lines on ties. It considers every possible contiguous line, including cases where a short line fails but a longer one passes. It tests at most one candidate per contiguous interval. The cost of measuring each candidate depends on the supplied test. Use separate calls for paragraphs with mandatory breaks.

`wrap_sound` proves that every line passes, concatenation restores the input tokens and no valid layout uses fewer lines. `wrap_none_iff` explains `.noLayout` when no partition works. `.overflow needed limit` reports the minimum required count when a layout exists but the box is too short. `fit_iff` proves that fitting succeeds exactly when a valid layout meets the limit. Empty input needs zero lines.

## Size one dialogue box for several translations
%%%
tag := "text-size-one-dialogue-box-for-several-translations"
%%%

Use `LineWrap.Box.minimumWidth` when the line count is fixed and the width is still open. Use `LineWrap.sharedWidth` to size a box for several samples. Each sample can use its own line limit, break rules and measurement function.

In this example, the English label needs four code points per line. The French label needs nine because the second line contains both “la” and “partie”.

Import `Gamelib.Presentation.Wrapping`.

```lean
namespace TextExamples.SizeOneDialogueBoxForSeveralTranslations
open Gamelib.LineWrap

def label (locale : String) : Box String where
  tokens := if locale == "fr" then ["Charger", "la", "partie"] else ["Load", "game"]
  limit := 2
  measure := fun words => (String.intercalate " " words).length

#guard (label "en").minimumWidth.toOption == some 4
#guard sharedWidth label ["en", "fr"] == .sized "fr" 9
#guard ((label "fr").layout 9).toOption == some [["Charger"], ["la", "partie"]]
#guard ((label "fr").layout 8).toOption == none
end TextExamples.SizeOneDialogueBoxForSeveralTranslations
```

`Box.allowed` defaults to accepting any line. Use it to restrict breaks independently of width. For example, reject a line beginning with closing punctuation. `Box.measure` receives the complete candidate line, so it can account for kerning or spacing. The search first finds a layout without a width limit. Its widest line supplies an upper bound for binary search. The measured width of a longer string can be smaller than that of a shorter one.

- `.sized sample width` names the first sample requiring that width. `sharedWidth_iff` proves that all supplied samples fit exactly at widths greater than or equal to the result.
- `.blocked sample issue` identifies the first sample that cannot fit at any width. Check its break rules for `.noLayout` or its line limit for `.overflow`.
- `.empty` means there were no samples. A sample with no tokens needs zero lines and zero width.

For variable text, include the substitutions you want to cover in the sample IDs. The bound applies only to those samples and their supplied metrics.

# Caption timing and space
%%%
tag := "text-caption-timing-and-space"
%%%

## Check whether a caption fits one playback interval
%%%
tag := "text-check-one-playback-interval"
%%%

A line plays from tick 0 until tick 4 and another starts at tick 4. Together they cover eight ticks. A caption spanning the handoff still extends beyond either individual line.

Import `Gamelib.Time.Runs.Enclosure`.

```lean
namespace TextExamples.CheckOnePlaybackInterval
open Gamelib

def playback := Window.prepareEnclosures [Window.mk 0 4, Window.mk 4 8]
#guard playback.lookup? (Window.mk 2 6) == none
#guard playback.lookup? (Window.mk 4 8) == some (Window.mk 4 8)

def takes := Window.prepareEnclosures [Window.mk 1 6, Window.mk 0 8, Window.mk 1 8]
#guard takes.lookup? (Window.mk 2 5) == some (Window.mk 0 8)
end TextExamples.CheckOnePlaybackInterval
```

Use `Window.prepareEnclosures` to search the original windows. Among windows that contain the entire query, `lookup?` returns the one with the latest stop. Equal stops favor the first input. `Window.prepareEnclosures_eq_none` characterizes a failed search. To allow handoffs between adjacent windows, use {ref "modeling-seek-display-runs"}[`Window.prepareRuns`].
