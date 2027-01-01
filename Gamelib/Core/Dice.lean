/-! Repeatable random numbers for simulations. The same seed gives the same rolls on each machine. -/

namespace Gamelib.Lab

/-- A repeatable source of random numbers. -/
structure Dice where
  state : UInt64
  deriving Repr, DecidableEq, Inhabited

/-- Mix all bits of a number (the finish of SplitMix64). -/
def scramble (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- Dice for one seed. The seed is mixed first. Without this, the dice of a seed would repeat the dice of the seed before it one
roll later, and the runs of a trial would depend on each other. -/
def Dice.ofSeed (seed : Nat) : Dice := ⟨scramble (scramble (.ofNat seed + 0x1234567) + 0x632BE59BD9B4E019)⟩

/-- A number below `sides` and the next dice. The result is zero if `sides` is zero. -/
def Dice.roll (d : Dice) (sides : Nat) : Nat × Dice :=
  let s := d.state + 0x9E3779B97F4A7C15
  (if sides = 0 then 0 else (scramble s >>> 11).toNat % sides,⟨s⟩)

/-- True in `percent` of 100 cases. -/
def Dice.chance (d : Dice) (percent : Nat) : Bool × Dice := let (n,d) := d.roll 100; (n < percent,d)

end Gamelib.Lab
