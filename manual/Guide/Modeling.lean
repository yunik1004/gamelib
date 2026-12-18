import VersoManual
import Guide.Modeling.Rules
import Guide.Modeling.Modifiers
import Guide.Modeling.Camera
import Guide.Modeling.Settings
import Guide.Modeling.Capacity
import Guide.Modeling.Movement
import Guide.Modeling.Sessions
import Guide.Modeling.Rhythm
import Guide.Modeling.Selection
import Guide.Modeling.Taps
import Guide.Modeling.HitTesting
import Guide.Modeling.Placement

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Modeling game systems" =>
%%%
tag := "modeling"
%%%

{include 1 Guide.Modeling.Rules}

{include 1 Guide.Modeling.Modifiers}

{include 1 Guide.Modeling.Camera}

{include 1 Guide.Modeling.Settings}

{include 1 Guide.Modeling.Capacity}

{include 1 Guide.Modeling.Movement}

{include 1 Guide.Modeling.Sessions}

{include 1 Guide.Modeling.Rhythm}

{include 1 Guide.Modeling.Selection}

{include 1 Guide.Modeling.Taps}

{include 1 Guide.Modeling.HitTesting}

{include 1 Guide.Modeling.Placement}

# Related guides
%%%
tag := "modeling-related-guides"
%%%

## {ref "systems"}[Checking interacting systems]
%%%
tag := "modeling-ref-systemschecking-interacting-systems"
%%%

- <a name="check-a-complete-feedback-recording"></a>{ref "systems-check-a-complete-feedback-recording"}[Check a complete feedback recording]
- <a name="assign-each-cue-to-one-trigger"></a>{ref "systems-assign-each-cue-to-one-trigger"}[Assign each cue to one trigger]
- <a name="synchronize-ui-sound-and-effects"></a>{ref "systems-synchronize-ui-sound-and-effects"}[Synchronize UI, sound and effects]

## {ref "planning"}[Planning routes and AI behavior]
%%%
tag := "modeling-ref-planningplanning-routes-and-ai-behavior"
%%%

- <a name="find-a-reachable-goal"></a>{ref "planning-find-a-reachable-goal"}[Find a reachable goal]
- <a name="find-the-cheapest-action-sequence"></a>{ref "planning-find-the-cheapest-action-sequence"}[Find the cheapest action sequence]
- <a name="minimize-energy-under-a-deadline"></a>{ref "planning-minimize-energy-under-a-deadline"}[Minimize energy under a deadline]
- <a name="compare-time-and-energy-across-deadlines"></a>{ref "planning-compare-time-and-energy-across-deadlines"}[Compare time and energy across deadlines]
- <a name="resume-or-interrupt-a-running-behavior"></a>{ref "planning-resume-or-interrupt-a-running-behavior"}[Resume or interrupt a running behavior]
- <a name="detect-a-routine-that-keeps-running"></a>{ref "planning-detect-a-routine-that-keeps-running"}[Detect a routine that keeps running]
- <a name="query-a-distant-tick"></a>{ref "planning-query-a-distant-tick"}[Query a distant tick]
- <a name="find-the-maximum-reachable-value"></a>{ref "planning-find-the-maximum-reachable-value"}[Find the maximum reachable value]
- <a name="check-for-an-escape-from-every-reachable-state"></a>{ref "planning-check-for-an-escape-from-every-reachable-state"}[Check for an escape from every reachable state]
- <a name="find-the-longest-return-to-a-goal"></a>{ref "planning-find-the-longest-return-to-a-goal"}[Find the longest return to a goal]

## {ref "economy"}[Economy and production]
%%%
tag := "modeling-ref-economyeconomy-and-production"
%%%

- <a name="sum-production-and-consumption-over-many-cycles"></a>{ref "economy-sum-production-and-consumption-over-many-cycles"}[Sum production and consumption over many cycles]
- <a name="size-a-reserve-for-repeated-production"></a>{ref "economy-size-a-reserve-for-repeated-production"}[Size a reserve for repeated production]
- <a name="find-the-first-inventory-shortage"></a>{ref "economy-find-the-first-inventory-shortage"}[Find the first inventory shortage]

## {ref "assets"}[Character assets and assembly]
%%%
tag := "modeling-ref-assetscharacter-assets-and-assembly"
%%%

- <a name="require-exactly-one-matching-accessory"></a>{ref "assets-require-exactly-one-matching-accessory"}[Require exactly one matching accessory]
- <a name="check-a-character-and-its-mounted-assets"></a>{ref "assets-check-a-character-and-its-mounted-assets"}[Check a character and its mounted assets]
- <a name="compare-mounted-assets"></a>{ref "assets-compare-mounted-assets"}[Compare mounted assets]
- <a name="select-compatible-assets-from-a-catalog"></a>{ref "assets-select-compatible-assets-from-a-catalog"}[Select compatible assets from a catalog]
- <a name="identify-conflicting-asset-rules"></a>{ref "assets-identify-conflicting-asset-rules"}[Identify conflicting asset rules]
- <a name="assemble-nested-assets"></a>{ref "assets-assemble-nested-assets"}[Assemble nested assets]
- <a name="check-a-supplied-assembly-against-the-plan"></a>{ref "assets-check-a-supplied-assembly-against-the-plan"}[Check a supplied assembly against the plan]
- <a name="rebuild-a-costume-after-a-rule-change"></a>{ref "assets-rebuild-a-costume-after-a-rule-change"}[Rebuild a costume after a rule change]

## {ref "audio"}[Audio and channel scheduling]
%%%
tag := "modeling-ref-audioaudio-and-channel-scheduling"
%%%

- <a name="limit-overlapping-sounds-and-effects"></a>{ref "audio-limit-overlapping-sounds-and-effects"}[Limit overlapping sounds and effects]
- <a name="simulate-voice-stealing-on-an-audio-bus"></a>{ref "audio-simulate-voice-stealing-on-an-audio-bus"}[Simulate voice stealing on an audio bus]
- <a name="guarantee-a-minimum-playback-time"></a>{ref "audio-guarantee-a-minimum-playback-time"}[Guarantee a minimum playback time]
- <a name="choose-effects-under-a-shared-budget"></a>{ref "audio-choose-effects-under-a-shared-budget"}[Choose effects under a shared budget]
- <a name="schedule-uninterrupted-clips-on-one-channel"></a>{ref "audio-schedule-uninterrupted-clips-on-one-channel"}[Schedule uninterrupted clips on one channel]
- <a name="play-every-clip-with-the-fewest-channels"></a>{ref "audio-play-every-clip-with-the-fewest-channels"}[Play every clip with the fewest channels]
- <a name="route-clips-to-eligible-channels"></a>{ref "audio-route-clips-to-eligible-channels"}[Route clips to eligible channels]
- <a name="keep-channel-changes-within-budget"></a>{ref "audio-keep-channel-changes-within-budget"}[Keep channel changes within budget]

## {ref "text"}[Localization and captions]
%%%
tag := "modeling-ref-textlocalization-and-captions"
%%%

- <a name="check-translations-and-display-budgets"></a>{ref "text-check-translations-and-display-budgets"}[Check translations and display budgets]
- <a name="fit-translated-dialogue-into-a-text-box"></a>{ref "text-fit-translated-dialogue-into-a-text-box"}[Fit translated dialogue into a text box]
- <a name="size-one-dialogue-box-for-several-translations"></a>{ref "text-size-one-dialogue-box-for-several-translations"}[Size one dialogue box for several translations]
- <a name="check-captions-against-audible-playback"></a>{ref "text-check-captions-against-audible-playback"}[Check captions against audible playback]
- <a name="size-a-panel-for-overlapping-captions"></a>{ref "text-size-a-panel-for-overlapping-captions"}[Size a panel for overlapping captions]
- <a name="share-a-caption-panel-across-locales"></a>{ref "text-share-a-caption-panel-across-locales"}[Share a caption panel across locales]
