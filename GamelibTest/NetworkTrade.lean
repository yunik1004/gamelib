import Gamelib.Simulation.Exchange.Batch
import Gamelib.Simulation.MarketConvergence
import Gamelib.Simulation.Prediction.Live
import Gamelib.Simulation.Prediction.Snapshot
import Gamelib.Simulation.StreamRecovery

/-! A delayed trade uses its historical price but spends current inventory.
A trusted snapshot replaces a missing command before the next sale. -/

namespace GamelibTest.NetworkTrade
open Gamelib Gamelib.LagCompensation Gamelib.System.Prediction

private inductive Key | coin | ore deriving DecidableEq, Hashable
private inductive Order | buy (lots : Nat) | sell (lots : Nat) deriving DecidableEq
private structure Fill where
  order : Order
  price : Nat
  deriving DecidableEq

private def market : LinearMarket Unit where
  keys := [()]
  intercept _ := 1
  weight _ _ := 1

private def history (tick : Nat) : Option Nat :=
  if tick < 9 then none else
    some (market.advance (fun _ => 6) (tick-9) ()).floor.toNat

private def opening : Stock Key
  | .coin => 30
  | .ore => 0

private def transfer (f : Fill) : Exchange Key :=
  match f.order with
  | .buy n => ⟨[(.coin,n*f.price)],[(.ore,n)]⟩
  | .sell n => ⟨[(.ore,n)],[(.coin,n*f.price)]⟩

private def trade : Gamelib.System (Stock Key) Fill Fill where
  initial := opening
  step stock fill := do
    let next ← (transfer fill).settleIndexed stock
    return ⟨next,[fill]⟩

private def submit (c : StreamRecovery) (s : Stock Key) (now : Nat) (packet : Packet Order) :=
  c.receive 3 history (fun price order => trade.step s ⟨order,price⟩) now packet

private def delayed : Packet Order := ⟨1,10,.buy 2⟩
private def gap := submit {} opening 11 delayed
#guard gap matches (⟨0,some 11⟩,.error .gap)
#guard gap.1.timeout? 12 2 == none
#guard submit ⟨1,none⟩ opening 14 delayed matches (⟨2,none⟩,.error .expired)
#guard submit ⟨1,none⟩ (fun _ => 1) 13 delayed matches (_, .error .rejected)

private def balances (s : Stock Key) := (s .coin,s .ore)

private def play : Option Bool := do
  let ready ← gap.1.timeout? 13 2
  let (cursor,result) := submit ready opening 13 delayed
  let bought ← result.toOption
  let (.error .stale) := (submit cursor bought.state 13 delayed).2 | none
  let (.error .stale) := (submit cursor bought.state 13 ⟨0,9,.buy 1⟩).2 | none
  let (next,sale) := submit cursor bought.state 13 ⟨2,11,.sell 1⟩
  let sold ← sale.toOption
  let guessed ← (Live.start trade 9 opening [⟨.buy 1,6⟩,⟨.buy 2,8⟩,⟨.sell 1,8⟩]).toOption
  let resumed ← (guessed.restore ⟨11,bought.state⟩).toOption
  let (confirmed,signals) ← (resumed.confirmBefore 12).toOption
  let (_,repeatSignals) ← (confirmed.confirmBefore 12).toOption
  let settled ← (Exchange.runIndexed opening
    (bought.signals ++ sold.signals |>.map transfer)).toOption
  return history 13 == some 10 && balances bought.state == (16,2) &&
    bought.signals == [⟨.buy 2,7⟩] && sold.signals == [⟨.sell 1,8⟩] &&
    next.expected == 3 && balances guessed.forecast.state == (16,2) &&
    balances sold.state == (24,1) && balances settled == balances sold.state &&
    balances confirmed.base == balances sold.state &&
    signals == sold.signals && repeatSignals.isEmpty

#guard play == some true

end GamelibTest.NetworkTrade
