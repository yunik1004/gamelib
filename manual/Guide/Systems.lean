import VersoManual
import Guide.Systems.Replay
import Guide.Systems.Ranking
import Guide.Systems.Receipts
import Guide.Systems.Saves
import Guide.Systems.Balance
import Guide.Systems.Progress
import Guide.Systems.Contrast
import Guide.Systems.Feedback
import Guide.Systems.Triggers
import Guide.Systems.Playback

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Checking interacting systems" =>
%%%
tag := "systems"
%%%

{include 1 Guide.Systems.Replay}

{include 1 Guide.Systems.Ranking}

{include 1 Guide.Systems.Receipts}

{include 1 Guide.Systems.Saves}

{include 1 Guide.Systems.Balance}

{include 1 Guide.Systems.Progress}

{include 1 Guide.Systems.Contrast}

{include 1 Guide.Systems.Feedback}

{include 1 Guide.Systems.Triggers}

{include 1 Guide.Systems.Playback}

# Related guides
%%%
tag := "systems-related-guides"
%%%

## {ref "economy"}[Economy and production]
%%%
tag := "systems-ref-economyeconomy-and-production"
%%%

- <a name="find-repeatable-gains"></a>{ref "economy-find-repeatable-gains"}[Find repeatable gains]
- <a name="bound-cash-over-any-number-of-trades"></a>{ref "economy-bound-cash-over-any-number-of-trades"}[Bound cash over any number of trades]
- <a name="check-crafting-and-exchanges-across-several-resources"></a>{ref "economy-check-crafting-and-exchanges-across-several-resources"}[Check crafting and exchanges across several resources]
- <a name="find-the-smallest-grants-that-unlock-crafting"></a>{ref "economy-find-the-smallest-grants-that-unlock-crafting"}[Find the smallest grants that unlock crafting]
- <a name="trade-off-grants-against-crafting-steps"></a>{ref "economy-trade-off-grants-against-crafting-steps"}[Trade off grants against crafting steps]
- <a name="compare-crafting-time-with-recipe-count"></a>{ref "economy-compare-crafting-time-with-recipe-count"}[Compare crafting time with recipe count]
- <a name="check-for-unlimited-production"></a>{ref "economy-check-for-unlimited-production"}[Check for unlimited production]

## {ref "controls"}[Input and focus]
%%%
tag := "systems-ref-controlsinput-and-focus"
%%%

- <a name="rebind-controls-across-contexts"></a>{ref "controls-rebind-controls-across-contexts"}[Rebind controls across contexts]
- <a name="reduce-the-number-of-physical-controls"></a>{ref "controls-reduce-the-number-of-physical-controls"}[Reduce the number of physical controls]
- <a name="replay-the-same-actions-after-rebinding"></a>{ref "controls-replay-the-same-actions-after-rebinding"}[Replay the same actions after rebinding]
- <a name="minimize-effort-across-a-replay"></a>{ref "controls-minimize-effort-across-a-replay"}[Minimize effort across a replay]
- <a name="find-actions-blocked-by-input-restrictions"></a>{ref "controls-find-actions-blocked-by-input-restrictions"}[Find actions blocked by input restrictions]
- <a name="choose-controls-during-live-play"></a>{ref "controls-choose-controls-during-live-play"}[Choose controls during live play]
- <a name="explain-why-live-controls-fail"></a>{ref "controls-explain-why-live-controls-fail"}[Explain why live controls fail]
- <a name="find-an-action-lost-after-rebinding"></a>{ref "controls-find-an-action-lost-after-rebinding"}[Find an action lost after rebinding]
- <a name="follow-controller-focus-across-screens"></a>{ref "controls-follow-controller-focus-across-screens"}[Follow controller focus across screens]
- <a name="restore-focus-through-nested-dialogs"></a>{ref "controls-restore-focus-through-nested-dialogs"}[Restore focus through nested dialogs]
- <a name="detect-unbounded-dialog-nesting"></a>{ref "controls-detect-unbounded-dialog-nesting"}[Detect unbounded dialog nesting]

## {ref "text"}[Localization and captions]
%%%
tag := "systems-ref-textlocalization-and-captions"
%%%

- <a name="find-ambiguous-controls-after-translation"></a>{ref "text-find-ambiguous-controls-after-translation"}[Find ambiguous controls after translation]
