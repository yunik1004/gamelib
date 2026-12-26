import Gamelib.Simulation.PointMatch
import Gamelib.Space.Blockout.Rumble.Review

/-! Play whole matches of several brawls. The same players meet in several arenas and collect points. -/

namespace Gamelib.Blockout.Rumble

/-- Play one match. Each round takes the next arena of a random order, and each player gets a random start. Players with a `grudge` go for the only leader.
`stages` holds the stage of each arena. The result has one row for each round with the place of each player. -/
def contest (arenas : Array (Rumble × Stage)) (m : PointMatch) (players : Array Seat) (dice : Lab.Dice) : List PointMatch.Row :=
  let (order,dice) := dice.shuffle (Array.range arenas.size)
  m.play players.size fun k crown =>
    match (order[k % (max 1 order.size)]?).bind (arenas[·]?) with
    | none => []
    | some (a,st) =>
      let dice := (Lab.Dice.mk (Lab.scramble (dice.state + 7919*(k+1).toUInt64)))
      let (at_,dice) := dice.shuffle (Array.range players.size)
      let seats := at_.map fun i => {players.getD i default with start := none}
      let places := (a.round st seats dice (crown.bind fun c => at_.findIdx? (· == c))).places.toArray
      (List.range players.size).map fun i => ((at_.findIdx? (· == i)).bind (places[·]?)).getD players.size

/-- Play `runs` matches in parallel with the seeds from `first` on. `cast` gives the players of each match. -/
def contests (arenas : List Rumble) (m : PointMatch) (runs : Nat) (cast : Nat → Lab.Dice → Array Seat) (first : Nat := 0) (tasks : Nat := 8) :
    List (Array Seat × List PointMatch.Row) :=
  Lab.sweepWith runs (tasks := tasks) (fun _ => (arenas.map fun a => let a := {a with level := a.level.copy}; (a,a.stage)).toArray) fun all k =>
    let players := cast (first+k) (.ofSeed (2*(first+k)+1000003))
    (players,contest all m players (.ofSeed (first+k)))

end Gamelib.Blockout.Rumble
