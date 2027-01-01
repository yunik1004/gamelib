/-! The order book of one good: offers of sellers and bids of buyers. A new order trades at once with the best orders of the other side, at their price. The rest waits. An older order comes first
among orders with the same price.

The book holds the goods of the offers and the coins of the bids. The caller takes them from the owners before a call and pays the owners of the fills. Nothing stops an owner from a trade with
their own order. -/

namespace Gamelib.OnlineWorld

/-- A waiting order. It leaves the book after the day `ends`. `no` is its number in the book. -/
structure Order where
  price : Nat
  amount : Nat
  owner : Nat
  ends : Nat
  no : Nat
  deriving Repr, DecidableEq, Inhabited

/-- A part of a waiting order that a new order took. -/
structure Fill where
  owner : Nat
  price : Nat
  amount : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Both sides are heaps: the best order has the number zero. -/
structure Book where
  offers : Array Order := #[]
  bids : Array Order := #[]
  count : Nat := 0
  /-- The units and the coins of all trades since the last call of `close`. -/
  units : Nat := 0
  coins : Nat := 0
  /-- The units in all offers and in all bids. -/
  stock : Nat := 0
  wanted : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace Book

@[inline] private def cheaper (a b : Order) : Bool := a.price < b.price || a.price = b.price && a.no < b.no
@[inline] private def dearer (a b : Order) : Bool := b.price < a.price || a.price = b.price && a.no < b.no

@[specialize] private def rise (first : Order → Order → Bool) : Nat → Array Order → Nat → Array Order
  | 0,l,_ => l
  | n+1,l,i => if i = 0 then l else
    let up := (i-1)/2
    if first l[i]! l[up]! then rise first n (l.swapIfInBounds i up) up else l
@[specialize] private def sink (first : Order → Order → Bool) : Nat → Array Order → Nat → Array Order
  | 0,l,_ => l
  | n+1,l,i =>
    let a := 2*i+1
    if l.size ≤ a then l else
    let k := if a+1 < l.size && first l[a+1]! l[a]! then a+1 else a
    if first l[k]! l[i]! then sink first n (l.swapIfInBounds i k) k else l
@[specialize] private def put (first : Order → Order → Bool) (l : Array Order) (o : Order) : Array Order :=
  let n := l.size
  rise first 64 (l.push o) n
@[specialize] private def drop (first : Order → Order → Bool) (l : Array Order) : Array Order := sink first 64 (l.swapIfInBounds 0 (l.size-1)).pop 0

def bestOffer (b : @& Book) : Option Nat := b.offers[0]?.map (·.price)
def bestBid (b : @& Book) : Option Nat := b.bids[0]?.map (·.price)

/-- Take up to `amount` units from orders that `ok` accepts, the best ones first. -/
@[specialize] private def take (first : Order → Order → Bool) (ok : Nat → Bool) (l : Array Order) (amount : Nat) : Array Order × Array Fill := Id.run do
  let mut l := l
  let mut left := amount
  let mut out := #[]
  for _ in [0:l.size] do
    if left = 0 || l.isEmpty then break
    let o := l[0]!
    if !ok o.price then break
    let n := min left o.amount
    left := left-n
    out := out.push ⟨o.owner,o.price,n⟩
    if n = o.amount then l := drop first l else l := l.modify 0 fun o => {o with amount := o.amount-n}
  return (l,out)

def Fill.units (l : Array Fill) : Nat := l.foldl (fun n f => n+f.amount) 0
def Fill.coins (l : Array Fill) : Nat := l.foldl (fun n f => n+f.amount*f.price) 0
private def counted (b : Book) (l : Array Fill) : Book := {b with units := b.units+Fill.units l, coins := b.coins+Fill.coins l}

/-- Buy up to `amount` units from offers of at most `limit` coins. -/
def buy (b : Book) (limit amount : Nat) : Book × Array Fill :=
  let l := b.offers
  let (offers,fills) := take cheaper (· ≤ limit) l amount
  (counted {b with offers, stock := b.stock-Fill.units fills} fills,fills)
/-- Sell up to `amount` units to bids of at least `limit` coins. -/
def sell (b : Book) (limit amount : Nat) : Book × Array Fill :=
  let l := b.bids
  let (bids,fills) := take dearer (limit ≤ ·) l amount
  (counted {b with bids, wanted := b.wanted-Fill.units fills} fills,fills)
/-- Add an offer or a bid that waits. Call `buy` or `sell` first, because this function does not trade. -/
def offer (b : Book) (owner price amount ends : Nat) : Book :=
  if amount = 0 then b else {b with offers := put cheaper b.offers ⟨price,amount,owner,ends,b.count⟩, count := b.count+1, stock := b.stock+amount}
def bid (b : Book) (owner price amount ends : Nat) : Book :=
  if amount = 0 then b else {b with bids := put dearer b.bids ⟨price,amount,owner,ends,b.count⟩, count := b.count+1, wanted := b.wanted+amount}

/-- End a day: the book without the old orders and with new counts, the old offers and the old bids. -/
def close (b : Book) (day : Nat) : Book × Array Order × Array Order :=
  let keep (first : Order → Order → Bool) (l : Array Order) := (l.filter (day < ·.ends)).foldl (put first) (.emptyWithCapacity l.size)
  let sum (l : Array Order) := l.foldl (fun n o => n+o.amount) 0
  let (oldOffers,oldBids) := (b.offers.filter (·.ends ≤ day),b.bids.filter (·.ends ≤ day))
  ({b with offers := keep cheaper b.offers, bids := keep dearer b.bids, units := 0, coins := 0, stock := b.stock-sum oldOffers, wanted := b.wanted-sum oldBids},oldOffers,oldBids)

/-- The coins in all bids. -/
def escrow (b : @& Book) : Nat := b.bids.foldl (fun n o => n+o.amount*o.price) 0

end Book
end Gamelib.OnlineWorld
