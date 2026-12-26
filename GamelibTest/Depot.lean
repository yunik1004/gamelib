import Gamelib.Core.Depot

namespace GamelibTest.Depot
open Gamelib

private def d : Depot 3 2 := ((Depot.empty 3 2).add 0 1 5).add 2 0
#guard d.count 0 1 == 5 && d.sum 1 == 5 && d.sum 0 == 1 && d.count 0 2 == 0 && d.count 9 0 == 0
#guard (d.move? 0 2 1 3).any fun x => x.count 0 1 == 2 && x.count 2 1 == 3 && x.sum 1 == 5 && x.made == d.made
-- A move to the same place changes nothing. More than the place has is refused, and so is an unknown place or item.
#guard (d.move? 0 0 1 5).any (·.counts == d.counts) && (d.move? 0 1 1 6).isNone && (d.move? 0 3 1).isNone && (d.move? 0 1 2).isNone
#guard (d.use? 0 1 5).any fun x => x.sum 1 == 0 && x.used == #[0,5] && x.made == #[1,5]
#guard (d.use? 1 1).isNone && (d.add 3 0).counts == d.counts && (d.add 0 2).counts == d.counts
#guard (d.useAll? 0 [(1,2),(0,1)]).isNone && (d.useAll? 0 [(1,2),(1,3)]).isSome && d.has 0 [(1,5)] && !d.has 0 [(1,6)]
example (d : Depot 3 2) : d.sum 1 + d.used.getD 1 0 = d.made.getD 1 0 := by simpa using d.nothing_lost (k := 1) (by decide)
-- New books for old items.
#guard let x := (Depot.ofCounts (places := 2) (items := 2) #[1,0,0,4] rfl).add 0 1 3; x.sum 1 == 7 && x.made == #[0,3]
end GamelibTest.Depot
