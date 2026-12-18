import Gamelib.Core.Precision

namespace GamelibTest.Precision
open Gamelib

private def grid : Precision := ⟨4,by decide⟩

#guard Precision.ofNat? 0 == none
#guard Precision.ofNat? 4 == some grid
#guard [(-3/8 : Rat),-1/8,-1/9,1/9,1/8,3/8].map grid.round == [-1/4,0,0,0,1/4,1/2]
#guard grid.round (7/4) == 7/4
#guard Precision.within 4 (1/8) 0
#guard !Precision.within 4 (1/8 + 1/1000) 0
#guard !Precision.within 4 (1/5) (1/5)
#guard !Precision.within 0 0 0
#guard (grid.quantity (⟨-1/3⟩ : Quantity Unit Rat)).value == -1/4

example (n : Precision) (x : Rat) : (n.round x).den ≤ n.divisions ∧
    2*n.divisions*(x-n.round x).abs ≤ 1 := ⟨n.round_den x,n.round_error x⟩

end GamelibTest.Precision
