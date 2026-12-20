import Gamelib.Verification.Save.Storage

/-! Check a replacement save before and after a restart. -/

open Gamelib

namespace SaveWriteTest

def slot : SaveSlot Nat := {durable := some 1, temporary := some 2}

#guard slot.checkWrite 3 some fun outcome live restored =>
  live == some (if outcome == .failed then 2 else 3) &&
  restored == some (if outcome == .persisted then 3 else 1)

#guard !(slot.checkWrite 3 some fun _ live restored => live == restored)
#guard !(slot.checkWrite 3 some fun _ live _ => live == some 3)
#guard !(slot.checkWrite 3 some fun _ _ restored => restored == some 1)

def decode (n : Nat) := if n == 0 then none else some (n+1)

#guard slot.checkWrite 0 decode fun outcome live restored =>
  live == (if outcome == .failed then some 3 else none) &&
  restored == (if outcome == .persisted then none else some 2)

#guard ({} : SaveSlot Nat).checkWrite 1 decode fun outcome live restored =>
  live == (if outcome == .failed then none else some 2) &&
  restored == (if outcome == .persisted then some 2 else none)

end SaveWriteTest
