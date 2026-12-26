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

Each section joins two or more parts of a game, such as input, saves, sound and the screen.

* Records: {ref "systems-replay-and-save-data"}[replay and save data], {ref "systems-save-slot-restart"}[recovery and migration of saves], {ref "systems-count-a-submitted-run-only-once"}[submissions].
* Play with others: {ref "systems-multiplayer-balance"}[matchmaking, rollback and markets], {ref "systems-save-a-time-trial-after-the-final-lap"}[time trials, leaderboards and seasons].
* Progress: {ref "systems-prerequisites-and-progress"}[prerequisites].
* Screen and sound: {ref "systems-interface-and-contrast"}[contrast], {ref "systems-feedback-and-playback"}[feedback], {ref "systems-check-feedback-while-a-game-runs"}[triggers], {ref "systems-trace-feedback-errors-to-replay-signals"}[signals and playback load].

For one part alone, see {ref "economy"}[economy], {ref "controls"}[input and focus] or {ref "text"}[text and captions].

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
