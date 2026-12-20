import Gamelib.Core.Budget

/-! Split a purchase between credits, a voucher and cash. -/

namespace GamelibTest.Funding
open Gamelib.Budget

private def shop : List (Fund String) := [⟨"credit",30,10⟩,⟨"voucher",7,20⟩,⟨"cash",8,8⟩]
#guard cover 15 shop == ⟨[⟨"credit",10,20⟩,⟨"voucher",5,2⟩,⟨"cash",0,8⟩],0⟩
#guard cover 25 shop == ⟨[⟨"credit",10,20⟩,⟨"voucher",7,0⟩,⟨"cash",8,0⟩],0⟩
#guard (cover 26 shop).shortfall == 1
#guard (cover 0 shop).debits.map Debit.remaining == [30,7,8]
#guard (cover 1 ([] : List (Fund String))).shortfall == 1
#guard cover 8 [⟨0,4,0⟩,⟨0,7,7⟩] == ⟨[⟨0,0,4⟩,⟨0,7,0⟩],1⟩
#guard (cover 100001 (List.replicate 100000 (Fund.mk 0 1 1))).shortfall == 1

end GamelibTest.Funding
