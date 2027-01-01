import VersoManual
import Guide.Systems.Replay
import Guide.Systems.Ranking
import Guide.Systems.Saves
import Guide.Systems.Balance
import Guide.Systems.Progress
import Guide.Systems.Feedback
import Guide.Systems.Triggers

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Checking interacting systems" =>
%%%
tag := "systems"
%%%

Each section joins two or more parts of a game, such as input, saves, sound and the screen.

* Records: {ref "systems-replay-and-save-data"}[replay and save data], {ref "systems-recover-prebattle-save"}[recovery and migration of saves], {ref "systems-count-a-submitted-run-only-once"}[submissions].
* Play with others: {ref "systems-multiplayer-balance"}[matchmaking, rollback and markets], {ref "systems-save-a-time-trial-after-the-final-lap"}[time trials, leaderboards and seasons].
* Progress: {ref "systems-prerequisites-and-progress"}[prerequisites].
* Screen and sound: {ref "systems-feedback-and-playback"}[feedback and contrast], {ref "systems-check-feedback-while-a-game-runs"}[triggers].

For one part alone, see {ref "economy"}[economy], {ref "controls"}[keys and screens] or {ref "text"}[text and captions].

{include 1 Guide.Systems.Replay}

{include 1 Guide.Systems.Saves}

{include 1 Guide.Systems.Ranking}

{include 1 Guide.Systems.Balance}

{include 1 Guide.Systems.Progress}

{include 1 Guide.Systems.Feedback}

{include 1 Guide.Systems.Triggers}
