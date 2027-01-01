import Gamelib.Tactic.Brief.Flow

/-! Look for common design mistakes behind the reasons to go on playing. This check is optional, and it does not measure fun. The author chooses the reasons and the limits. A hook is one reason to go on playing, such as a risk that pays or a defeat close to the goal.
Each kind of hook has a typical mistake that makes it worthless, and most of these mistakes can be measured. The pairs of hook and mistake follow
[a list by Gogna](https://x.com/gognaa/status/2137959034422776174), in our own words. -/

namespace Gamelib.DesignDoc
open Lean

/-- A reason to go on playing. `pull` tells what it gives to the player, and `trap` asks for the mistake that makes it worthless. -/
structure Brief.Hook where
  title : String
  pull : String
  trap : String
  deriving Repr, DecidableEq, Inhabited

namespace Brief.Hook

/-- The dangerous way pays more. Measure it with `Lab.unused` and `Lab.obvious?`. -/
def risk : Hook := ⟨"Risk that pays","The player can take a dangerous way for a greater prize, and sees both before the choice.","Is the safe way still the better one for some players or moments?"⟩
/-- Take the prize or risk it. Measure it with `Lab.Pot.issues`. -/
def pot : Hook := ⟨"One step more","The player can take a growing prize now or risk it for the next step.","Is there a moment at which a good player stops, and does the player decide this alone?"⟩
/-- Measure it with `Lab.Streak.endless`. -/
def streak : Hook := ⟨"Streak","Good play without a break pays more and more.","Can one move alone keep the streak alive for ever?"⟩
def timing : Hook := ⟨"Exact moment","The same press gives more at the exact moment.","Does the usual press still work, and can the player see or hear the moment before it comes?"⟩
/-- Measure it with `Lab.obvious?`. -/
def offer : Hook := ⟨"One of several","The player keeps one of several good offers, so each game becomes different.","Is one offer the best in every situation?"⟩
/-- Measure it with `Lab.combos`. -/
def synergy : Hook := ⟨"Things that fit together","Two plain things together do more than their sum.","Are there pairs that feel strong, or did the balance make all of them equal?"⟩
/-- Measure it with `Lab.uncountered`. -/
def counter : Hook := ⟨"Strong against, weak against","Each strong thing is weak against another one, so players adapt.","Does the choice before the fight decide it alone?"⟩
/-- Measure it with `Lab.neglected`. -/
def supply : Hook := ⟨"One supply, two needs","The same scarce supply pays for two things that the player needs.","Do players use both, and does waiting refill the supply for free?"⟩
def warning : Hook := ⟨"Danger with a sign","Each attack shows itself first, so a hit is the player's own mistake.","Is the sign longer than the reaction of a new player, and does each attack have its own sign?"⟩
def spike : Hook := ⟨"Short time of power","The hunted player becomes the hunter for some seconds.","Is the power rare enough to stay special, and does the player see its end coming?"⟩
/-- Measure it with `Lab.comebacks`, `Lab.early` and `Lab.feigned`. -/
def comeback : Hook := ⟨"Way back","A player who is behind can still win.","Does the help give a chance and not the win, does it end when the gap closes, and does nobody fail on purpose to get it?"⟩
def closing : Hook := ⟨"Space that closes","The place becomes smaller and brings the players together.","Do the players lose to each other and not to the border?"⟩
/-- Measure it with `Lab.Defeat.close`. -/
def almost : Hook := ⟨"Almost there","After a defeat the player sees how near the goal was.","Is the shown way the true one, and are some defeats really near the goal?"⟩
/-- Measure it with `Lab.Defeat.wasted`. -/
def again : Hook := ⟨"Next try at once","After a defeat the player acts again at once.","How much time goes into waiting and into parts that the player knows already?"⟩
def surprise : Hook := ⟨"Rare great prize","Most prizes are small and a few are great.","Does each prize give something, does bad luck end at some time, and is it free of real money?"⟩
def ghost : Hook := ⟨"Race against yourself","The rival is the player's own best try.","Is there a rival near the skill of each player, and not only the best of the world?"⟩
def secret : Hook := ⟨"Hidden way","A curious player finds a faster or richer way.","Is there a clue, and does the way ask for skill and save enough?"⟩
/-- Measure it with `Flow.peaks`, `Flow.climax` and `Lab.endsHighest`. -/
def wave : Hook := ⟨"Tension and rest","Hard moments and quiet ones follow each other, and the hardest comes at the end.","Is there real rest, and is a later peak higher than the ones before?"⟩
def tool : Hook := ⟨"Tool that opens the world","The player sees a closed place early and comes back later with the tool for it.","Is the tool also useful outside of the closed places?"⟩
/-- Measure it with `Lab.loners`. -/
def systems : Hook := ⟨"Rules that meet","Simple rules act on each other, so players find their own solutions.","Does each thing touch at least two others, and do clever solutions stay allowed?"⟩

/-- Measure it with `Lab.wishless`. -/
def wish : Hook := ⟨"A next wish","There is always something near to save for or to reach.","Is a useful prize still open until shortly before the end?"⟩
/-- Measure it with `Lab.undecided` and `Lab.early`. -/
def finish : Hook := ⟨"The last steps count","The result stays open until near the end, so the last steps are the most exciting ones.","Can the last steps still change the result in many games?"⟩

/-- All kinds above. Take the few that fit your game, and add your own. A game that wants all of them has none. -/
def known : List Hook := [risk,pot,streak,timing,offer,synergy,counter,supply,warning,spike,comeback,closing,almost,again,surprise,ghost,secret,wave,tool,systems,wish,finish]

end Brief.Hook

/-- List the hooks without a row, a test of the mistake or a play test. -/
def Brief.hookIssues {K : Type} [DecidableEq K] [ToString K] (rows : List (Brief K)) (hooks : List (Hook × List String × List K)) : List String :=
  let titles := hooks.map (·.1.title)
  let rowOf (label : String) := rows.find? fun r => r.sampleLabels.contains (Brief.fullLabel (rows.flatMap (·.sampleLabels)) label)
  (if hooks.isEmpty then ["the brief names no reason to go on playing"] else []) ++
  ((titles.eraseDups.filter (1 < titles.count ·)).map (s!"hook '{·}' is repeated")) ++
  hooks.flatMap fun (h,samples,tests) =>
    (if Text.isBlank h.title || Text.isBlank h.pull || Text.isBlank h.trap then [s!"hook '{h.title}' is incomplete"] else []) ++
    (if samples.isEmpty then [s!"hook '{h.title}' has no sample against its mistake. {h.trap}"] else []) ++
    ((samples.filter fun l => (rowOf l).isNone).map (s!"hook '{h.title}' names the unknown sample '{·}'")) ++
    (if tests.isEmpty then [s!"hook '{h.title}' names no row with a play test"] else []) ++
    tests.flatMap fun k => match rows.find? (·.key == k) with
      | none => [s!"hook '{h.title}' names missing row '{k}'"]
      | some r => if r.findings.any (· matches .review _) then [] else [s!"row '{k}' has no play test for hook '{h.title}'"]

/-- Require a reason to go on playing, and evidence for each one. An entry holds the hook, the samples that rule out its mistake, and the rows with a `.review` that lets people judge it. End a short
label with `…`, as in the aims. The check reads names only. It cannot see whether a sample measures the mistake, and no sample shows that the game is fun: only the play test can. -/
def guardBriefHooks {K : Type} [DecidableEq K] [ToString K] (rows : List (Brief K)) (hooks : List (Brief.Hook × List String × List K)) :
    Elab.Command.CommandElabM Unit := throwIssues (Brief.hookIssues rows hooks)

/-! ## The wave of a flow -/

/-- The highest strain of each stretch between two quiet beats. A beat with the role `rest` or `story` is quiet. -/
def Flow.peaks (f : Flow) : List Nat :=
  let quiet (b : Flow.Beat) : Bool := b.role == .rest || b.role == .story
  (f.beats.splitBy fun a b => quiet a == quiet b).filterMap fun l => if l.any quiet then none else some ((l.map (·.strain)).foldl max 0)

/-- The last stretch is the hardest, and there are at least two stretches. An equal stretch before it is not allowed. -/
def Flow.climax (f : Flow) : Bool := match f.peaks.reverse with
  | last :: rest@(_ :: _) => rest.all (· < last)
  | _ => false

end Gamelib.DesignDoc
