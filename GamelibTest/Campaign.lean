import Gamelib.Verification.Balance.Campaign

/-! Tests for players on a road of stages: lives, gates, coins and players who stop. -/

namespace GamelibTest.CampaignCases
open Gamelib Gamelib.Lab Gamelib.Campaign

/-- Each stage needs as many losses as its number before the win. -/
def stubborn (n : Nat) : Road := {stages := n,attempt := fun t _ => {won := t.stage ≤ t.losses,seconds := 100,pay := if t.stage ≤ t.losses then 10 else 0}}
def daily : Habit := {name := "one visit",visits := 1,seconds := 600}
def way (r : Road) (h : Habit := daily) (days : Nat := 30) : Journey := r.travel h days (.ofSeed 1)

-- One, two and three tries: six tries of 100 seconds fill one visit.
#guard let j := way (stubborn 3); j.done && j.tries == 6 && j.days == 1 && j.visits == 1 && j.worst == 2 && j.played == 600 && j.coins == 30 && j.earned == 30 && j.lastDay == 1
#guard let j := way (stubborn 4); j.done && j.tries == 10 && j.days == 2
#guard let j := way (stubborn 4) daily 1; !j.done && j.won 2 && !j.won 3 && j.quit == none
#guard (way (stubborn 0)).days == 0 && (way (stubborn 0)).done && (way (stubborn 3) daily 0).tries == 0
#guard (way (stubborn 3) {daily with visits := 0} 4).tries == 0

/-! ## Lives: one comes back after 1000 seconds -/
def frail (capacity : Nat) : Road := {stubborn 5 with lives := some {capacity,period := 1000}}
-- Ten losses with two lives a day: five visits end early, and the sixth day brings the last win.
#guard let j := way (frail 2); j.blocked == 5 && j.done && j.days == 6
#guard (way (frail 20)).blocked == 0
-- Without a pause between the visits a life must come back during the play.
#guard let j := way (frail 1) {daily with awake := 0,night := 0} 40; 0 < j.blocked && !j.done

/-! ## Gates -/
def starry : Road := {stages := 3,attempt := fun t _ => {won := true,seconds := 100,stars := min 3 (t.stars+1)},gates := [0,0,5]}
-- Two stars after two stages. The player goes back until the gate opens.
#guard let j := way starry; j.done && j.stars == [3,2,1] && j.log.reverse.map (·.stage) == [0,1,0,1,0,2]
-- A gate that never opens ends the way when no earlier stage can help, or takes all days.
#guard (way {starry with gates := [1]}).quit == some 0
#guard let j := way {starry with gates := [0,0,9]} daily 3; !j.done && j.stars == [3,3,0]
#guard starry.shut 3 == [] && {starry with gates := [0,0,7]}.shut 3 == [2] && {starry with gates := [1]}.shut 3 == [0] && {starry with gates := [0,0,6]}.shut 3 == []

/-! ## Coins -/
def helped : Road := {stages := 2,coins := 5,attempt := fun t _ => {won := t.stage == 0 || 12 ≤ t.coins,seconds := 100,pay := 4,cost := if 12 ≤ t.coins then 12 else 0}}
#guard let j := way helped; j.done && j.tries == 3 && j.coins == 5 && j.earned == 12 && j.spent == 12 && j.unpaid == 0
-- A cost above the coins shows as unpaid.
#guard let j := way {helped with attempt := fun _ _ => {won := true,seconds := 1,cost := 7}}; j.coins == 0 && j.spent == 5 && j.unpaid == 9
example (r : Road) (h : Habit) (d : Dice) : (r.travel h 30 d).coins+(r.travel h 30 d).spent = r.coins+(r.travel h 30 d).earned := r.travel_fair h 30 d

/-! ## Players who stop, and groups of players -/
def moody : Habit := {daily with stops := fun losses => if 2 ≤ losses then 100 else 0}
#guard (way (stubborn 4) moody).quit == some 2 && (way (stubborn 4) moody).tries == 5
def crowd (h : Habit) (r : Road := {stages := 3,attempt := fun t d => {won := (d.chance (if t.stage == 1 then 25 else 90)).1,seconds := 60}}) : List Journey := r.travels h 20 200 1000
#guard finished (crowd daily) == 1 && finished [] == 0
#guard let l := crowd {daily with stops := fun _ => 30}; finished l < 3/4 && (quits l).map (fun x => x.1) == [0,1,2] && ((quits l).map (fun x => x.2)).sum == l.countP (·.quit.isSome) && (quits l).all fun x => x.1 == 1 || x.2 < 30
#guard walls (crowd daily) 3 2 == [1] && walls (crowd daily) 3 0 == [0,1,2] && walls (crowd daily) 4 0 == [0,1,2]
#guard typical (crowd daily) (·.tries) 50 ≤ typical (crowd daily) (·.tries) 90
#guard blockedShare [way (frail 2)] == 5/6 && blockedShare [] == 0
#guard spentShare [way helped] == 1 && spentShare [] == 0

/-! ## Recorded games -/
def records : Array (Array Attempt) := #[#[⟨true,30,2,5,0⟩],#[⟨false,40,0,0,0⟩,⟨true,50,3,9,0⟩]]
#guard let j := way (ofRecords records); j.done && j.stars == [2,3] && j.earned == 14
#guard !(way (ofRecords (records.push #[])) daily 2).done
end GamelibTest.CampaignCases
