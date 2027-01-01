import VersoManual
import Guide.Modeling.Rules
import Guide.Modeling.Modifiers
import Guide.Modeling.Camera
import Guide.Modeling.Settings
import Guide.Modeling.Capacity
import Guide.Modeling.Movement
import Guide.Modeling.Sessions
import Guide.Modeling.Placement

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Modeling game systems" =>
%%%
tag := "modeling"
%%%

Write one rule or schedule as a definition, then check it.

* Rules: {ref "modeling-model-rules-and-check-assumptions"}[rules and their assumptions], {ref "modeling-combine-stat-modifiers"}[stats and modifiers], {ref "modeling-sessions-and-interaction"}[sessions].
* Cameras and collisions: {ref "modeling-movement-and-collision"}[movement and collision], {ref "modeling-route-a-camera-around-a-panel"}[camera routes and race checkpoints].
* Schedules: {ref "modeling-seek-through-setting-changes"}[settings], {ref "modeling-identify-the-bookings-at-peak-demand"}[peak demand].
* Constraints: {ref "modeling-placement-and-constraints"}[placement], {ref "modeling-select-a-minimum-cost-subsequence"}[a cheapest selection].

To check several parts together, see {ref "systems"}[interacting systems]. For routes and AI, see {ref "planning"}[planning].

{include 1 Guide.Modeling.Rules}

{include 1 Guide.Modeling.Modifiers}

{include 1 Guide.Modeling.Camera}

{include 1 Guide.Modeling.Movement}

{include 1 Guide.Modeling.Settings}

{include 1 Guide.Modeling.Capacity}

{include 1 Guide.Modeling.Sessions}

{include 1 Guide.Modeling.Placement}
