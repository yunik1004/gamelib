import Gamelib.World.Rule

/-! Give, buy and sell between any two things that hold goods: people, shops, ships and guilds.

Orders: `offer` proposes to `target` what the text `what` lists, for example `3 rope for 12 coin`. `accept` takes the offer of `target`. `refuse` drops it. `give` gives `amount` of `what` to `target`.
Both must be within `reach` meters, or have no bodies. An offer ends after `patience` seconds. A deal moves all goods or none. -/

namespace Gamelib.World.Rules

structure Offer where
  source : Id
  target : Id
  gives : List (String × Nat)
  asks : List (String × Nat)
  until_ : Float
  deriving Repr, BEq, Inhabited

/-- Read `3 rope, 1 map for 12 coin`. Nothing stands for a present or a request without a price. -/
def Offer.read? (text : String) : Option (List (String × Nat) × List (String × Nat)) := do
  let side (s : String) : Option (List (String × Nat)) := ((s.splitOn ",").map (·.trimAscii.toString)).filter (· != "") |>.mapM fun item => do
    let (n,good) ← match item.splitOn " " with | n :: rest => some (n,rest) | _ => none
    let k ← n.toNat?
    guard (0 < k && !good.isEmpty)
    return (" ".intercalate good,k)
  match (" " ++ text ++ " ").splitOn " for " with
  | [a] => some (← side a,[])
  | [a,b] => some (← side a,← side b)
  | _ => none

/-- Two things are near enough to trade. -/
private def close (w : World) (i j : Id) (reach : Float) : Bool := match w.thing? i,w.thing? j with
  | some a,some b => i != j && (a.parts.isEmpty || b.parts.isEmpty || (a.at_ - b.at_).length ≤ reach + a.reach + b.reach)
  | _,_ => false

def trade (reach : Float := 2) (patience : Float := 30) : Rule (Array Offer) := .keep "trade" (fun _ => #[]) fun w offers => Id.run do
  let mut out : Array Change := #[]
  let mut open_ := offers.filter fun o => w.time < o.until_ && (w.thing? o.source).isSome && (w.thing? o.target).isSome
  for o in w.orders do
    let some j := o.target | continue
    if o.verb == "give" then
      if close w o.who j reach then out := out.push (.deal [⟨some o.who,some j,o.what,o.amount.floor.toUInt64.toNat⟩])
    else if o.verb == "offer" then
      if let some (gives,asks) := Offer.read? o.what then
        open_ := (open_.filter fun p => !(p.source == o.who && p.target == j)).push ⟨o.who,j,gives,asks,w.time + patience⟩
        out := out.push (.event {kind := "offer",who := some o.who,whom := some j,what := o.what})
    else if o.verb == "accept" || o.verb == "refuse" then
      if let some p := open_.find? fun p => p.source == j && p.target == o.who then
        if o.verb == "refuse" || close w o.who j reach then
          open_ := open_.filter fun q => !(q.source == j && q.target == o.who)
          if o.verb == "accept" then
            out := out.push (.deal ((p.gives.map fun (g,n) => ⟨some j,some o.who,g,n⟩) ++ p.asks.map fun (g,n) => ⟨some o.who,some j,g,n⟩))
  return (out,open_)

end Gamelib.World.Rules
