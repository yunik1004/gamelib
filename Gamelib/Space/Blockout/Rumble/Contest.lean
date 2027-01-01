import Gamelib.Simulation.PointMatch
import Gamelib.Space.Blockout.Rumble.Review

/-! Play whole matches of several brawls. The same players meet in several arenas and collect points. -/

namespace Gamelib.Blockout.Rumble

/-- Play one match. Each round takes the next arena of a random order, and each player gets a random start. Players with a `grudge` go for the only leader.
Each arena comes with its stage. The result has one row for each round with the place of each player. `rank` reads the places from a round, one for each seat and 0 for the best one. A game can
use its own order, such as the number of opponents that a player threw out. -/
def contest (arenas : Array (Rumble × Stage)) (m : PointMatch) (players : Array Seat) (dice : Lab.Dice) (rank : Round → List Nat := Round.places) : List PointMatch.Row :=
  let (order,dice) := dice.shuffle (Array.range arenas.size)
  m.play players.size fun k crown =>
    match (order[k % (max 1 order.size)]?).bind (arenas[·]?) with
    | none => []
    | some (a,st) =>
      let dice := (Lab.Dice.mk (Lab.scramble (dice.state + 7919*(k+1).toUInt64)))
      let (at_,dice) := dice.shuffle (Array.range players.size)
      let seats := at_.map fun i => {players.getD i default with start := none}
      let places := (rank (a.round st seats dice (crown.bind fun c => at_.findIdx? (· == c)))).toArray
      (List.range players.size).map fun i => ((at_.findIdx? (· == i)).bind (places[·]?)).getD players.size

/-- Play `runs` matches in parallel with the seeds from `first` on. `cast` gives the players of each match. `rank` is the order of the places as in `contest`. -/
def contests (arenas : List Rumble) (m : PointMatch) (runs : Nat) (cast : Nat → Lab.Dice → Array Seat) (first : Nat := 0) (tasks : Nat := 8)
    (rank : Round → List Nat := Round.places) :
    List (Array Seat × List PointMatch.Row) :=
  Lab.sweepWith runs (tasks := tasks) (fun _ => (arenas.map fun a => let a := {a with level := a.level.copy}; (a,a.stage)).toArray) fun all k =>
    let players := cast (first+k) (.ofSeed (2*(first+k)+1000003))
    (players,contest all m players (.ofSeed (first+k)) rank)

/-- The part of the matches that player 0 wins, first as `cast` gives it and then with a pilot who only hides and always looks at the ground. The seeds are the same. If the second number is not clearly smaller, the points
reward a player who avoids each fight. Then let `rank` or the points count what a player does to the others. -/
def hidden (arenas : List Rumble) (m : PointMatch) (runs : Nat) (cast : Nat → Lab.Dice → Array Seat) (first : Nat := 0) (tasks : Nat := 8)
    (rank : Round → List Nat := Round.places) : Rat × Rat :=
  let won (cast : Nat → Lab.Dice → Array Seat) : Rat :=
    let l := contests arenas m runs cast first tasks rank
    mkRat (l.countP fun (players,rows) => m.champion? players.size rows == some 0) l.length
  (won cast,won fun k dice => (cast k dice).modify 0 fun s => {s with pilot := {s.pilot with hides := 100, care := 100}})

end Gamelib.Blockout.Rumble
