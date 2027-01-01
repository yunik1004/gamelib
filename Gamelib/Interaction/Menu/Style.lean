import Gamelib.Core.Decimal
import Gamelib.Core.Foundation.Lists
import Gamelib.Interaction.Menu.Shape
import Gamelib.Interaction.SRGB

/-! A style system for all screens of a game interface: tokens for color, type, angle, space, time and sound.

Screens name tokens and carry no numbers of their own, so one change reaches each screen. Each token has a meaning in plain words. The checks find two tokens
with one meaning, turns that are too steep, type sizes that look alike, text that is too small for a device, and colors that a player with a color
vision deficiency confuses. They cannot tell whether a style is attractive. -/

namespace Gamelib.Menu

structure Token (A : Type) where
  name : String
  value : A
  means : String
  deriving Repr, BEq, Inhabited

/-- A typeface at one size. The caller measures the font and gives upper bounds. Widths and heights are shares of `size`. `wide` belongs to letters of
Chinese, Japanese and Korean and to full-width signs, `narrow` to all others. `cap` is the height of a capital letter and `least` the smallest contrast
ratio on each ground. -/
structure Face where
  size : Rat
  narrow : Rat := 3/5
  wide : Rat := 1
  line : Rat := 6/5
  cap : Rat := 7/10
  least : Rat := 9/2
  deriving Repr, BEq, Inhabited

/-- A letter that needs a whole square: Hangul syllables and letters, kana, ideographs and full-width signs. -/
def full (c : Char) : Bool :=
  let n := c.toNat
  0x1100 ≤ n && n ≤ 0x115f || 0x2e80 ≤ n && n ≤ 0xa4cf || 0xac00 ≤ n && n ≤ 0xd7a3 ||
  0xf900 ≤ n && n ≤ 0xfaff || 0xfe30 ≤ n && n ≤ 0xfe6f || 0xff00 ≤ n && n ≤ 0xff60 || 0xffe0 ≤ n && n ≤ 0xffe6

/-- An upper bound for the width of a line, if the numbers of the face are upper bounds for its letters. Kerning that moves letters together keeps the bound. -/
def Face.width (f : Face) (s : String) : Rat := s.toList.foldl (fun w c => w + if full c then f.wide else f.narrow) 0 * f.size

/-- `turns` holds half tangents, `times` holds ticks, `sounds` holds the length of each sound in ticks, and `gaps` and type sizes hold units of the picture. -/
structure Style where
  colors : List (Token RGB)
  faces : List (Token Face)
  turns : List (Token Rat) := [⟨"level",0,"text that must be read fast"⟩]
  gaps : List (Token Rat) := []
  times : List (Token Nat) := []
  sounds : List (Token Nat) := []
  deriving Repr, BEq

/-- Limits of the designer. `steep` is the greatest angle of a text in degrees and `spread` the smallest ratio between two neighboring type sizes. -/
structure Style.Limits where
  steep : Float := 12
  spread : Rat := 6/5
  most : Nat := 10
  deriving Repr

inductive Style.Issue where
  | twice (token : String)
  | blank (token : String)
  /-- Two tokens of one kind have the same meaning. -/
  | synonyms (a b : String)
  /-- Two color tokens have one value, so the player cannot tell them apart. -/
  | same (a b : String)
  | steep (token : String) (degrees : Float)
  | near (a b : String)
  /-- More type sizes, angles or colors than the limit. -/
  | many (kind : String) (n : Nat)
  deriving Repr, BEq

namespace Style

private def common {A : Type} (l : List (Token A)) : List Issue :=
  (l.filterMap fun t => if t.name == "" || t.means == "" then some (.blank t.name) else none) ++
  (pairsOf l).flatMap fun (a,b) => (if a.name == b.name then [.twice a.name] else []) ++ if a.means == b.means then [.synonyms a.name b.name] else []

def issues (s : Style) (l : Limits := {}) : List Issue :=
  common s.colors ++ common s.faces ++ common s.turns ++ common s.gaps ++ common s.times ++ common s.sounds ++
  ((pairsOf s.colors).filterMap fun (a,b) => if a.value == b.value then some (.same a.name b.name) else none) ++
  (s.turns.filterMap fun t => if l.steep < (turnDegrees t.value).abs then some (.steep t.name (turnDegrees t.value)) else none) ++
  ((pairsOf s.faces).filterMap fun (a,b) =>
    let (x,y) := (min a.value.size b.value.size,max a.value.size b.value.size)
    if y < l.spread*x then some (.near a.name b.name) else none) ++
  ([("colors",s.colors.length),("faces",s.faces.length),("turns",s.turns.length)].filterMap fun (k,n) => if l.most < n then some (.many k n) else none)

private def value? {A : Type} (l : List (Token A)) (n : String) : Option A := (l.find? (·.name == n)).map (·.value)
def color? (s : Style) (n : String) : Option RGB := value? s.colors n
def face? (s : Style) (n : String) : Option Face := value? s.faces n
def turn? (s : Style) (n : String) : Option Rat := value? s.turns n
def time (s : Style) (n : String) : Nat := (value? s.times n).getD 0
def gap (s : Style) (n : String) : Rat := (value? s.gaps n).getD 0
def sound? (s : Style) (n : String) : Option Nat := value? s.sounds n
end Style

/-! ## Color vision -/

/-- `red`, `green` and `blue` name the missing kind of cone. `gray` sees only luminance. -/
inductive Vision where | full | red | green | blue | gray deriving Repr, BEq, DecidableEq

/-- Linear light of an sRGB byte, rounded. Use `SRGB.channel` for exact bounds. -/
def linear (v : UInt8) : Float :=
  let x := v.toNat.real/255
  if x ≤ 0.04045 then x/12.92 else ((x+0.055)/1.055).pow 2.4

/-- The linear light that stands for a color in this kind of vision. The matrices are those of Machado, Oliveira and Fernandes (2009) for a complete deficiency.
They describe an average observer. -/
def Vision.see (v : Vision) (c : RGB) : Float × Float × Float :=
  let (r,g,b) := (linear c.red,linear c.green,linear c.blue)
  let cut (x : Float) := max 0 (min 1 x)
  let by_ (a b' c d e f x y z : Float) := (cut (a*r+b'*g+c*b),cut (d*r+e*g+f*b),cut (x*r+y*g+z*b))
  match v with
  | .full => (r,g,b)
  | .red => by_ 0.152286 1.052583 (-0.204868) 0.114503 0.786281 0.099216 (-0.003882) (-0.048116) 1.051998
  | .green => by_ 0.367322 0.860646 (-0.227968) 0.280085 0.672501 0.047413 (-0.011820) 0.042940 0.968881
  | .blue => by_ 1.255528 (-0.076749) (-0.178779) (-0.078411) 0.930809 0.147602 0.004733 0.691367 0.303900
  | .gray => let y := 0.2126*r+0.7152*g+0.0722*b; (y,y,y)

/-- The CIE XYZ values (white D65) of the color in this kind of vision. The luminance `y` of white is 1. -/
def Vision.xyz (v : Vision) (c : RGB) : Float × Float × Float :=
  let (r,g,b) := v.see c
  (0.4124*r+0.3576*g+0.1805*b,0.2126*r+0.7152*g+0.0722*b,0.0193*r+0.1192*g+0.9505*b)

/-- The CIE 1976 color difference (CIELAB, white D65) of two colors in one kind of vision. About 2 is the smallest difference that a trained eye sees side by side. For marks
in a moving game, choose a limit that is many times larger. -/
def Vision.apart (v : Vision) (a b : RGB) : Float :=
  let lab (c : RGB) : Float × Float × Float :=
    let (x,y,z) := v.xyz c
    let f (t : Float) := if 0.008856 < t then t.pow (1/3) else 7.787*t+16/116
    let (x,y,z) := (f (x/0.9505),f y,f (z/1.089))
    (116*y-16,500*(x-y),200*(y-z))
  let ((l,m,n),(p,q,r)) := (lab a,lab b)
  ((l-p)*(l-p)+(m-q)*(m-q)+(n-r)*(n-r)).sqrt

/-- Pairs of color tokens that a player can confuse in some kind of vision, with the difference. Give the pairs that must differ, for example the colors of damage and of healing. -/
def Style.confused (s : Style) (must : List (String × String)) (least : Float) (eyes : List Vision := [.full,.red,.green,.blue,.gray]) : List (String × String × Vision × Float) :=
  must.flatMap fun (a,b) => eyes.filterMap fun v => match s.color? a,s.color? b with
    | some x,some y => let d := v.apart x y; if d < least then some (a,b,v,d) else none
    | _,_ => some (a,b,v,0)

/-! ## Text size at a distance -/

/-- A display and the place of the player. The picture is `units` high and fills `height` centimeters. `arc` is the smallest height of a capital
letter in minutes of arc. ISO 9241-303 is a common reference for this measure. The caller chooses the number and states its source. -/
structure Device where
  name : String
  height : Float
  distance : Float
  arc : Float
  units : Rat := 1080
  deriving Repr

namespace Device
/-- The visual angle of a length on the screen in minutes of arc. -/
def arcOf (d : Device) (length : Rat) : Float := 120*Angle.degrees (real length*d.height/real d.units/(2*d.distance)).atan
/-- An upper bound for the solid angle of an area in square units, in steradians: the area divided by the square of the distance. -/
def solid (d : Device) (area : Rat) : Float := let k := d.height/real d.units/d.distance; real area*k*k
/-- Type tokens that are too small on this device, with their capital height in minutes of arc. `scale` is the text size setting of the player. -/
def small (d : Device) (s : Style) (scale : Rat := 1) : List (String × Float) :=
  s.faces.filterMap fun t => let a := d.arcOf (scale*t.value.cap*t.value.size); if a < d.arc then some (t.name,a) else none
end Device

/-! ## Exact light of the tokens -/

/-- A style with the exact luminance bounds of its colors. Build it once with `Style.look`, because the bounds need long fractions. -/
structure Look extends Style where
  light : List (String × SRGB.Bounds)

def Style.look (s : Style) (iterations : Nat := 14) : Look := {s with light := s.colors.map fun t => (t.name,SRGB.luminance t.value iterations)}

/-- True only if the exact contrast of the two tokens is at least `least`. A case that the bounds cannot decide counts as false. -/
def Look.clear (l : Look) (ink ground : String) (least : Rat) : Bool := match l.light.lookup ink,l.light.lookup ground with
  | some a,some b => SRGB.compareBounds a b least == .pass
  | _,_ => false
/-- True only if the ink is clear on each shade of a linear-light ramp between the two grounds. -/
def Look.clearRamp (l : Look) (ink a b : String) (least : Rat) : Bool := match l.light.lookup ink,l.light.lookup a,l.light.lookup b with
  | some i,some x,some y => SRGB.compareBounds i ⟨min x.low y.low,max x.high y.high⟩ least == .pass
  | _,_,_ => false

/-- The style with other inks, so that each pair of an ink, a ground and a least contrast is clear. An ink goes in small steps toward white or black and stops at the first color that is clear on all its
grounds, so it changes as little as this way allows. The grounds stay. Nothing if an ink cannot be clear on all its grounds. -/
def Style.mended (s : Style) (pairs : List (String × String × Rat)) (iterations : Nat := 14) : Option Style :=
  (pairs.map (·.1)).eraseDups.foldlM (init := s) fun s ink => do
    let old ← s.color? ink
    let grounds ← (pairs.filter (·.1 == ink)).mapM fun (_,g,least) => (s.color? g).map fun c => (SRGB.luminance c iterations,least)
    let clear (c : RGB) : Bool := let x := SRGB.luminance c iterations; grounds.all fun (g,least) => SRGB.compareBounds x g least == .pass
    let move (k goal v : Nat) : UInt8 := ((v*(32-k) + goal*k + 16)/32).toUInt8
    let step (k goal : Nat) : RGB := ⟨move k goal old.red.toNat,move k goal old.green.toNat,move k goal old.blue.toNat⟩
    let new ← ((List.range 33).flatMap fun k => [step k 255,step k 0]).find? clear
    return {s with colors := s.colors.map fun t => if t.name == ink then {t with value := new} else t}

/-- A row changes its ground and its ink at the same time. If one of the two is lighter by the ratio `r` at both ends, it stays lighter by `r` during the whole blend
in linear light. Swapped roles, such as white on black to black on white, pass through equal light and fall outside of this statement. -/
theorem blend_keeps {ink0 ink1 ground0 ground1 r t : Rat} (a : r*(ground0+1/20) ≤ ink0+1/20) (b : r*(ground1+1/20) ≤ ink1+1/20) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    r*((1-t)*ground0+t*ground1+1/20) ≤ (1-t)*ink0+t*ink1+1/20 := by
  have x := Rat.mul_nonneg (show 0 ≤ 1-t by grind) (show 0 ≤ ink0+1/20-r*(ground0+1/20) by grind)
  have y := Rat.mul_nonneg t0 (show 0 ≤ ink1+1/20-r*(ground1+1/20) by grind)
  grind
end Gamelib.Menu
