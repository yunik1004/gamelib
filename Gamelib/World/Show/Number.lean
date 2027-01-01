/-! Numbers as text for a screen: whole, in groups, short for idle games, as a clock and as a chance.

The texts do not lie: a short number never shows more than there is, a countdown shows zero only at the end, and a chance above zero never shows as `0%`.

Limits: numbers go through `Float`, so a whole number above about nine quadrillion loses its last digits. -/

namespace Gamelib.World.Show

/-- A number as text, rounded to a whole number. -/
def whole (x : Float) : String := if x.isFinite then (if x.round < 0 then "-" else "") ++ toString x.abs.round.toUInt64.toNat else "-"
/-- The number of a meter for a player. A rest above zero never shows as zero. -/
def whole' (x : Float) : String := if 0 < x && x < 1 then "1" else whole x

/-- How a number looks.
* `whole` rounds. `rest` does too, but shows no zero while something is left.
* `grouped` puts the sign between groups of three digits. `short` shows three digits and a unit, such as `1.23M`. Without a unit for the size it writes `1.23e45`.
* `clock` shows seconds as `1:05` or `1:02:03` and rounds down. `countdown` rounds up.
* `chance` shows a part from 0 to 1 in percent. -/
inductive Form where
  | whole | rest | grouped (sign : String := ",") | short (units : List String := ["","K","M","B","T"]) | clock | countdown | chance
  deriving Repr, BEq, DecidableEq, Inhabited

private def count (x : Float) : Nat := (max 0 (min x 1e18)).floor.toUInt64.toNat

/-- A number with fixed places, cut and not rounded. -/
def fixed (x : Float) (places : Nat) : String :=
  let n := count (x*10.0^places.toFloat*(1 + 1e-12))
  let p := 10^places
  if places == 0 then toString n else s!"{n/p}." ++ ((toString (p + n%p)).drop 1).toString

private def groups (sign : String) (s : String) : String :=
  let l := s.toList
  String.join <| l.zipIdx.map fun (c,i) => (if 0 < i && (l.length - i)%3 == 0 then sign else "") ++ c.toString

private def places (m : Float) : Nat := if m < 10 then 2 else if m < 100 then 1 else 0

private def shorten (units : List String) (x : Float) : String :=
  if x < 1000 then toString (count x) else
  -- The power of ten. The correction keeps the front part from 1 to 10 in spite of rounding.
  let k := x.log10.floor
  let k := if 10.0^(k + 1) ≤ x then k + 1 else if x < 10.0^k then k - 1 else k
  let n := count k
  match units[n/3]? with
  | some u => let m := x/10.0^((n/3)*3).toFloat; fixed m (places m) ++ u
  | none => fixed (x/10.0^k) 2 ++ s!"e{n}"

private def time (n : Nat) : String :=
  let two (k : Nat) : String := if k < 10 then s!"0{k}" else toString k
  if n < 3600 then s!"{n/60}:{two (n%60)}" else s!"{n/3600}:{two (n/60%60)}:{two (n%60)}"

private def percent (p : Float) : String :=
  if p ≤ 0 then "0%" else if 1 ≤ p then "100%" else if p < 0.001 then "<0.1%" else if 0.999 < p then ">99.9%" else
  let t := (p*1000).round.toUInt64.toNat
  if t%10 == 0 then s!"{t/10}%" else if 100 ≤ t && t ≤ 900 then s!"{(t + 5)/10}%" else s!"{t/10}.{t%10}%"

/-- The text of a number in a form. What is no number gives a line. -/
def Form.say (f : Form) (x : Float) : String :=
  let sign (g : Float → String) : String := if x < 0 then "-" ++ g (-x) else g x
  if !x.isFinite then "-" else match f with
  | .whole => Show.whole x
  | .rest => whole' x
  | .grouped s => sign fun x => groups s (Show.whole x)
  | .short u => sign (shorten u)
  | .clock => sign fun x => time (count (x + 1e-6))
  | .countdown => time (count (x - 1e-6).ceil)
  | .chance => percent x

end Gamelib.World.Show
