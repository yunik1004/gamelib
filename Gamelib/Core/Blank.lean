/-! Check authored text for blank fields. The check does not depend on a font or renderer. -/

namespace Gamelib.Text

/-- Return true for empty text or text that contains only spaces, controls,
selected invisible formatting marks or Hangul fillers. Keep all marks in nonblank text. -/
def isBlank (s : String) : Bool :=
  s.toList.all fun c =>
    let n := c.toNat
    n ≤ 0x20 || (0x7f ≤ n && n ≤ 0xa0) || n == 0xad || n == 0x061c ||
    n == 0x115f || n == 0x1160 || n == 0x1680 || n == 0x180e ||
    (0x2000 ≤ n && n ≤ 0x200f) || (0x2028 ≤ n && n ≤ 0x202f) ||
    (0x205f ≤ n && n ≤ 0x206f) || n == 0x3000 || n == 0x3164 ||
    (0xfe00 ≤ n && n ≤ 0xfe0f) || n == 0xfeff || n == 0xffa0 ||
    (0xe0100 ≤ n && n ≤ 0xe01ef)

end Gamelib.Text
