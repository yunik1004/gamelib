import Gamelib.Core.Decimal
import Gamelib.Interaction.Menu.Style
import Gamelib.Presentation.Wrapping

/-! One picture of a game interface as data: irregular plates in drawing order with tilted text.

`Screen.issues` finds the ground of each text by itself. It walks from the plate of the text to the plates below until one piece holds the whole text area. Each color on
this way must give enough contrast. The check also finds text that leaves its plate, breaks into too many lines, lies under another plate or outside of the safe area.

Give one screen for each language, aspect ratio, text size and state, with the longest names and the greatest numbers. A check sees only the screens that it gets. -/

namespace Gamelib.Menu

/-- The paint of a plate. Each name is a color token. With `mix`, each of the colors can lie behind each letter. `fade` runs between two colors in linear light. -/
inductive Fill where
  | flat (color : String)
  | mix (colors : List String)
  | fade (a b : String)
  deriving Repr, BEq

def Fill.colors : Fill → List String | .flat c => [c] | .mix l => l | .fade a b => [a,b]

/-- Where a language can break a line. `spaces` breaks between words, and Korean text can use it too. `letters` breaks between any two wide letters, but no line starts with a sign of
`start` and none ends with a sign of `stop`. A run of narrow letters, such as a number, stays whole. -/
inductive Breaks where
  | spaces
  | letters (start : List Char := "、。，．・：；！？」』）】〉》ー…ぁぃぅぇぉっゃゅょァィゥェォッャュョ".toList) (stop : List Char := "「『（【〈《".toList)
  deriving Repr, BEq

namespace Breaks
def tokens (b : Breaks) (s : String) : List String := match b with
  | .spaces => (s.splitOn " ").filter (· != "")
  | .letters .. => (s.toList.foldl (fun (l : List (List Char)) c => match l with
      | (d :: w) :: rest => if full c || full d then [c] :: (d :: w) :: rest else (c :: d :: w) :: rest
      | _ => [[c]]) []).reverse.map fun w => String.ofList w.reverse
def join (b : Breaks) (l : List String) : String := match b with | .spaces => " ".intercalate l | .letters .. => String.join l
def allowed (b : Breaks) (l : List String) : Bool := match b with
  | .spaces => true
  | .letters start stop => !((l.head?.bind (·.toList.head?)).any start.contains) && !((l.getLast?.bind (·.toList.getLast?)).any stop.contains)
/-- The fewest lines that are not wider than `width`. `none` means that some word is too long or that no allowed break fits. -/
def wrap (b : Breaks) (face : Face) (width : Rat) (s : String) : Option (List String) :=
  if face.width s ≤ width then some [s] else
  (LineWrap.wrap (fun l => b.allowed l && face.width (b.join l) ≤ width) (b.tokens s)).map (·.map b.join)
end Breaks

inductive Align where | left | center | right deriving Repr, BEq

/-- A text on a plate. `at_` is the upper left corner of the first line, or its middle or right end. The names are tokens of the style. The text can use `lines` lines of `width` units. -/
structure Label where
  text : String
  face : String
  ink : String
  at_ : P
  width : Rat
  lines : Nat := 1
  align : Align := .left
  turn : String := "level"
  deriving Repr, Inhabited

/-- One plate with its text. `needed` means that nothing may cover it and that it must lie in the safe area. `opens` names the entry that a pointer selects here.
A screen reader reads the elements in the order of `order`. Zero means that it skips the element, so use this only for decoration.
`say` replaces the texts of the labels for the reader. -/
structure Element where
  name : String
  shape : Shape := []
  fill : Fill := .flat ""
  labels : List Label := []
  needed : Bool := true
  opens : Option String := none
  order : Nat := 0
  say : Option String := none
  deriving Repr, Inhabited

/-- The elements from the back to the front. `back` fills the whole picture behind them. -/
structure Screen where
  name : String
  width : Rat
  height : Rat := 1080
  back : Fill
  elements : List Element
  breaks : Breaks := .spaces
  /-- The safe area begins this share of the width and of the height inside of each border. -/
  safe : Rat := 1/20
  deriving Repr

/-- Limits of the designer. `pad` is the empty border around each text. `target` is the smallest side of the upright box around a pointer target, or zero without a pointer. -/
structure Screen.Limits where
  pad : Rat := 4
  target : Rat := 0
  /-- The text size setting of the player. -/
  scale : Rat := 1
  deriving Repr

inductive Screen.Issue where
  /-- No token of the style has this name. -/
  | token (element name : String)
  | shape (element : String)
  /-- No allowed way to break the text fits into its lines. The text would be cut off. -/
  | cut (element text : String)
  | spills (element text : String)
  | unsafe_ (element : String)
  | covered (element by_ : String)
  /-- Two texts of one element lie over each other. -/
  | tangled (element a b : String)
  /-- The contrast of the text on this ground is too small or not decided. -/
  | faint (element text ground : String)
  | small (element : String)
  | clash (a b : String)
  /-- The screen reader skips an element with text, reads an empty text, or two elements have one place in the order. -/
  | silent (element : String)
  | mute (element : String)
  | order (a b : String)
  | twice (element : String)
  deriving Repr, BEq

namespace Screen
def view (s : Screen) : Convex := [⟨0,0⟩,⟨s.width,0⟩,⟨s.width,s.height⟩,⟨0,s.height⟩]
def safeArea (s : Screen) : Convex :=
  let (x,y) := (s.safe*s.width,s.safe*s.height)
  [⟨x,y⟩,⟨s.width-x,y⟩,⟨s.width-x,s.height-y⟩,⟨x,s.height-y⟩]
def element? (s : Screen) (name : String) : Option Element := s.elements.find? (·.name == name)

/-- The lines of a label and its exact text area. `none` means that a token is missing or the text does not fit. -/
def lay (s : Screen) (look : Style) (l : Label) (scale : Rat := 1) : Option (List String × Quad) := do
  let face ← look.face? l.face
  let turn ← look.turn? l.turn
  let face := {face with size := scale*face.size}
  let lines ← s.breaks.wrap face l.width l.text
  guard (lines.length ≤ l.lines)
  let w := lines.foldl (fun w t => max w (face.width t)) 0
  let back := match l.align with | .left => 0 | .center => w/2 | .right => w
  return (lines,{at_ := l.at_-.turn turn ⟨back,0⟩, width := w, height := lines.length*face.line*face.size, turn})

/-- The paints that can lie behind a text area of element `i`, from the front to the back. -/
def grounds (s : Screen) (i : Nat) (q : Quad) : List Fill := Id.run do
  let mut out := #[]
  for e in (s.elements.take (i+1)).reverse do
    if !e.shape.apart [q.corners] then
      out := out.push e.fill
      if e.shape.carries q then return out.toList
  return (out.push s.back).toList

/-- The paint at a point. -/
def paint (s : Screen) (p : P) : Fill := ((s.elements.reverse.find? (·.shape.holds p)).map (·.fill)).getD s.back
/-- The entry that a pointer selects at a point. The front plate decides, and a plate without an entry blocks the plates below. -/
def hit (s : Screen) (p : P) : Option String := (s.elements.reverse.find? (·.shape.holds p)).bind (·.opens)

/-- What a screen reader says for one element. -/
def _root_.Gamelib.Menu.Element.speech (e : Element) : String := e.say.getD (" ".intercalate (e.labels.map (·.text)))

/-- What a screen reader says, in its order. -/
def spoken (s : Screen) : List String :=
  ((s.elements.filter (0 < ·.order)).mergeSort fun a b => a.order ≤ b.order).map (·.speech)

/-- Issues of an element that opens something: its size, its place and later entries over it. -/
private def entryIssues (s : Screen) (l : Limits) (e : Element) (later : List Element) : List Issue := Id.run do
  let mut out := #[]
  let (a,b,c,d) := e.shape.bounds
  if c-a < l.target || d-b < l.target || e.shape.isEmpty then out := out.push (.small e.name)
  if e.needed && !e.shape.all (·.all s.safeArea.holds) then out := out.push (.unsafe_ e.name)
  for f in later do
    if f.opens.isSome && !e.shape.apart f.shape then out := out.push (.clash e.name f.name)
  return out.toList

/-- Issues of an element in the order of the screen reader. -/
private def readerIssues (s : Screen) (e : Element) : List Issue :=
  if e.order == 0 then if e.needed && !e.labels.isEmpty then [.silent e.name] else [] else
  (if e.speech.trimAscii.isEmpty then [.mute e.name] else []) ++
  match s.elements.find? fun f => f.name != e.name && f.order == e.order with
  | some f => if e.name < f.name then [.order e.name f.name] else []
  | none => []

/-- Issues of one label of element `i`: its tokens, its lines, its place and its contrast on each ground. -/
private def labelIssues (s : Screen) (look : Look) (l : Limits) (i : Nat) (e : Element) (later : List Element) (t : Label) : List Issue := Id.run do
  let mut out := #[]
  for (n,ok) in [(t.face,(look.face? t.face).isSome),(t.turn,(look.turn? t.turn).isSome),(t.ink,(look.color? t.ink).isSome)] do
    unless ok do out := out.push (.token e.name n)
  let some (_,q) := s.lay look.toStyle t l.scale | return (out.push (.cut e.name t.text)).toList
  if !e.shape.isEmpty && !e.shape.carries q l.pad then out := out.push (.spills e.name t.text)
  if e.needed && !q.corners.all s.safeArea.holds then out := out.push (.unsafe_ e.name)
  if e.needed then
    for f in later do
      if !f.shape.apart [q.corners] then out := out.push (.covered e.name f.name)
  let least := ((look.face? t.face).map (·.least)).getD 21
  for g in s.grounds i q do
    let ok := match g with
      | .fade a b => look.clearRamp t.ink a b least
      | g => g.colors.all (look.clear t.ink · least)
    unless ok do out := out.push (.faint e.name t.text (",".intercalate g.colors))
  return out.toList

/-- All issues of the screen, element by element from the back to the front. -/
def issues (s : Screen) (look : Look) (l : Limits := {}) : List Issue := Id.run do
  let unknown (element : String) (f : Fill) : List Issue := (f.colors.filter fun c => (look.color? c).isNone).map (.token element)
  let mut out := (unknown "" s.back).toArray
  let mut later := s.elements
  for e in s.elements, i in [0:s.elements.length] do
    later := later.drop 1
    if later.any fun f => f.name == e.name then out := out.push (.twice e.name)
    unless e.shape.isEmpty do
      unless e.shape.valid do out := out.push (.shape e.name)
      out := out ++ unknown e.name e.fill
    if e.opens.isSome then out := out ++ s.entryIssues l e later
    out := out ++ s.readerIssues e
    let laid := e.labels.filterMap fun t => (s.lay look.toStyle t l.scale).map fun x => (t.text,x.2.corners)
    for (t,q) in laid, k in [0:laid.length] do
      for (u,r) in laid.drop (k+1) do
        unless q.apart r do out := out.push (.tangled e.name t u)
    for t in e.labels do out := out ++ s.labelIssues look l i e later t
  return out.toList

/-- Elements that use a color for another purpose. `uses` lists for a color token the first letters of the names of all elements that may show it, as paint or as ink. The list `back`
stands for the ground. A color without a row is free. -/
def misused (s : Screen) (uses : List (String × List String)) : List (String × String) :=
  ((("back",s.back.colors) :: s.elements.map fun e => (e.name,(if e.shape.isEmpty then [] else e.fill.colors) ++ e.labels.map (·.ink))).flatMap fun (n,l) =>
    l.eraseDups.filterMap fun c => match uses.lookup c with
      | some names => if names.any (n.startsWith ·) then none else some (n,c)
      | none => none)

/-! ## The first glance -/

private def cells (s : Screen) (cols rows : Nat) : List P :=
  (List.range rows).flatMap fun j : Nat => (List.range cols).map fun i : Nat => ⟨s.width*(2*i+1)/(2*cols),s.height*(2*j+1)/(2*rows)⟩

private def paints (s : Screen) (cols rows : Nat) : List Fill := (s.cells cols rows).map s.paint
private def unlike (a b : List Fill) : Rat := mkRat ((a.zip b).countP fun (p,q) => p != q) a.length

/-- The share of sample points where two screens show other paint. The points form a grid of 32 times 18. A player who knows the menu sees this difference before any word.
The measure ignores pictures, text and motion. -/
def differ (a b : Screen) (cols : Nat := 32) (rows : Nat := 18) : Rat := unlike (a.paints cols rows) (b.paints cols rows)

/-- Pairs of screens that look too much alike, with their difference. It uses the grid of `differ`. -/
def alike (l : List Screen) (least : Rat) : List (String × String × Rat) :=
  let l := l.map fun s => (s.name,s.paints 32 18)
  l.zipIdx.flatMap fun (a,i) => (l.drop (i+1)).filterMap fun b => let d := unlike a.2 b.2; if d < least then some (a.1,b.1,d) else none

/-- How a selected entry differs from the same entry without the selection. -/
inductive Mark where
  | shape
  /-- An element exists only while the entry is selected, for example an arrow. -/
  | extra (element : String)
  | text
  /-- Only a hue or a brightness changes. -/
  | paint
  deriving Repr, BEq

/-- Compare the picture with the selection on `entry` with a picture that selects another one. A corner must move at least `move` units to count as a changed shape. A new
element counts only if it opens no entry itself and touches a box of `reach` units around this entry. -/
def marks (selected other : Screen) (entry : String) (move : Rat := 8) (reach : Rat := 40) : List Mark :=
  match selected.elements.find? (·.opens == some entry),other.elements.find? (·.opens == some entry) with
  | some a,some b =>
    let (p,q) := (a.shape.flatten,b.shape.flatten)
    let moved := p.length != q.length || (p.zip q).any fun (x,y) => move*move ≤ (x-y).sq
    let (x,y,z,w) := a.shape.bounds
    let near := Shape.box (x-reach) (y-reach) (z-x+2*reach) (w-y+2*reach)
    (if moved then [.shape] else []) ++
    ((selected.elements.filter fun e =>
      let changed := (other.element? e.name).all fun f => !f.shape.flatten.all e.shape.flatten.contains
      !e.shape.isEmpty && changed && e.name != a.name && e.opens.isNone && !e.shape.apart near).map (.extra ·.name)) ++
    (if (a.labels.map fun l => (l.face,l.text)) != b.labels.map (fun l => (l.face,l.text)) then [.text] else []) ++
    if a.fill != b.fill || a.labels.map (·.ink) != b.labels.map (·.ink) then [.paint] else []
  | _,_ => []

/-- The upper left corner of a free upright box of this size, as near as possible to `wish`. Use it for a notice or a hint. The box lies in the safe area and `gap` units away from the boxes around all
elements that count. Nothing if there is no such place. -/
def room (s : Screen) (w h : Rat) (wish : P) (gap : Rat := 0) (counts : Element → Bool := (·.needed)) : Option P :=
  let taken := (s.elements.filter fun e => counts e && !e.shape.isEmpty).map (·.shape.bounds)
  let (x0,y0) := (s.safe*s.width,s.safe*s.height)
  let (x1,y1) := (s.width - x0 - w,s.height - y0 - h)
  if x1 < x0 || y1 < y0 then none else
  let clip (a b x : Rat) : Rat := max a (min b x)
  -- The nearest place lies at the wish or touches an edge in each direction.
  let xs := (clip x0 x1 wish.x :: taken.flatMap fun (a,_,c,_) => [a - gap - w,c + gap]).filter fun x => x0 ≤ x && x ≤ x1
  let ys := (clip y0 y1 wish.y :: taken.flatMap fun (_,b,_,d) => [b - gap - h,d + gap]).filter fun y => y0 ≤ y && y ≤ y1
  let far (p : P) : Rat := (p.x - wish.x)*(p.x - wish.x) + (p.y - wish.y)*(p.y - wish.y)
  ((xs.flatMap fun x => ys.map (⟨x,·⟩)).filter fun p => taken.all fun (a,b,c,d) => p.x + w + gap ≤ a || c + gap ≤ p.x || p.y + h + gap ≤ b || d + gap ≤ p.y).foldl (init := none) fun m p =>
    if m.all (far p < far ·) then some p else m

/-- A rough number for the pull on the eye: the share of the picture times the contrast ratio with the paint behind the middle, and twice as much if the element
moves. It knows no faces, no meaning and no habit of reading. Use it to find a decoration that beats the thing that matters, and test the first look with players. -/
def pull (s : Screen) (style : Style) (moving : List String := []) : List (String × Float) :=
  let light (f : Fill) : Float :=
    let l := f.colors.filterMap style.color?
    (l.foldl (fun x c => x+(Vision.gray.see c).1) 0)/(max 1 l.length).real
  let rows := s.elements.zipIdx.filterMap fun (e,i) => if e.shape.isEmpty then none else
    let (a,b,c,d) := e.shape.bounds
    let behind := {s with elements := s.elements.take i}.paint ⟨(a+c)/2,(b+d)/2⟩
    let (x,y) := (light e.fill,light behind)
    some (e.name,real (e.shape.area/(s.width*s.height))*((max x y+0.05)/(min x y+0.05)-1)*(if moving.contains e.name then 2 else 1))
  rows.mergeSort fun a b => b.2 ≤ a.2
end Screen
end Gamelib.Menu
