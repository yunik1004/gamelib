import Gamelib.Core.Decimal
import Gamelib.Interaction.Menu.Screen
import Std.Data.HashSet

/-! The pages of a game interface, their cursors and buttons. Find traps, silent buttons and loss by habit, and count the presses for a task.

A `Nav` lists the pages with their entries in one state of the game. Give one `Nav` for each state that matters, for example an empty and a full bag. The outcome of an
entry is only a name. `ScreenFlow` checks gestures and layouts, and `Verification.Focus` searches widget panels. This module is for menus with a cursor. -/

namespace Gamelib.Menu

/-- What the player means. A `Pad` maps it to a button of the device. -/
inductive Cmd where
  | up | down | left | right
  /-- Move by one page of a long list. -/
  | fastUp | fastDown
  | ok | back
  | key (name : String)
  deriving Repr, BEq, DecidableEq, Hashable

inductive Does where
  /-- Open a page on top of this one. -/
  | go (page : String)
  /-- Put a page in the place of this one, for example the next tab. -/
  | turn (page : String)
  /-- Do something in the game, then close this many pages. -/
  | act (name : String) (closes : Nat := 0)
  deriving Repr, BEq, DecidableEq

/-- `harm` marks a loss that the player cannot take back, for example the sale of the last sword. `locked` gives the reason why the entry refuses. -/
structure Entry where
  name : String
  does : Does
  harm : Bool := false
  locked : Option String := none
  deriving Repr, BEq

/-- One page. `columns` is 1 for a list. In a grid, the cursor moves by rows and stops at the borders. `keys` are direct commands. They come before the usual meaning of a button.
`remembers` keeps the row for the next visit. `asks` marks a question before a loss. `empty` explains a page without entries, and `idle` answers a
button that does nothing here. A blank `idle` means silence. -/
structure Page where
  name : String
  entries : List Entry
  columns : Nat := 1
  jump : Nat := 5
  keys : List (Cmd × Entry) := []
  closes : Bool := true
  remembers : Bool := true
  asks : Bool := false
  empty : String := ""
  idle : String := "This button does nothing here."
  deriving Repr, BEq, Inhabited

/-- All entries with the button that uses them. -/
def Page.all (p : Page) : List (Cmd × Entry) := p.entries.map (.ok,·) ++ p.keys

/-- `roots` are the pages that the game itself opens and ends, for example the title, a battle or a choice in a talk. The player closes all other pages. -/
structure Nav where
  pages : List Page
  roots : List String
  deriving Repr, BEq

/-- The open pages with their cursors, the front page first, and the remembered rows. -/
structure At where
  stack : List (String × Nat)
  memory : List (String × Nat) := []
  deriving Repr, BEq, DecidableEq, Hashable

inductive Answer where
  | moved | edge
  | opened (page : String)
  | turned (page : String)
  | closed
  | did (name : String)
  | refused (reason : String)
  /-- Nothing tells the player that the press arrived. -/
  | silent
  deriving Repr, BEq, DecidableEq

def Answer.kind : Answer → String
  | .moved => "moved" | .edge => "edge" | .opened _ => "opened" | .turned _ => "turned" | .closed => "closed" | .did _ => "did" | .refused _ => "refused" | .silent => "silent"

namespace Nav
def page? (n : Nav) (name : String) : Option Page := n.pages.find? (·.name == name)
def start (n : Nav) (page : String) : At := {stack := [(page,0)]} |> fun a => if (n.page? page).isSome then a else {a with stack := []}

private def store (p : Page) (row : Nat) (m : List (String × Nat)) : List (String × Nat) :=
  if p.remembers then ((p.name,row) :: m.filter (·.1 != p.name)).mergeSort (fun a b => a.1 ≤ b.1) else m
private def row (n : Nav) (m : List (String × Nat)) (page : String) : Nat := match n.page? page with
  | some p => if p.remembers then min ((m.lookup page).getD 0) (p.entries.length-1) else 0
  | none => 0

/-- Close the front page. The last page stays open. -/
def close (n : Nav) (a : At) : At := match a.stack with
  | (name,i) :: x :: l => {stack := x :: l, memory := match n.page? name with | some p => store p i a.memory | none => a.memory}
  | _ => a

private def perform (n : Nav) (a : At) (e : Entry) : Answer × At :=
  if let some why := e.locked then (if why == "" then .silent else .refused why,a) else
  match e.does,a.stack with
  | .go p,_ => if (n.page? p).isNone then (.silent,a) else (.opened p,{a with stack := (p,n.row a.memory p) :: a.stack})
  | .turn p,(name,i) :: l =>
    if (n.page? p).isNone then (.silent,a) else
    let m := match n.page? name with | some q => store q i a.memory | none => a.memory
    (.turned p,{stack := (p,n.row m p) :: l, memory := m})
  | .turn _,[] => (.silent,a)
  | .act name k,_ => (.did name,(List.range k).foldl (fun a _ => n.close a) a)

/-- One press. A list runs around from its last row to its first row. -/
def press (n : Nav) (a : At) (c : Cmd) : Answer × At := match a.stack with
  | [] => (.silent,a)
  | (name,i) :: l => match n.page? name with
    | none => (.silent,a)
    | some p =>
      let idle : Answer × At := (if p.idle == "" then .silent else .refused p.idle,a)
      let size := p.entries.length
      let to (j : Nat) : Answer × At := if j == i then (.edge,a) else (.moved,{a with stack := (name,j) :: l})
      match p.keys.lookup c with
      | some e => n.perform a e
      | none => match c with
        | .back => if p.closes && !l.isEmpty then (.closed,n.close a) else idle
        | .ok => match p.entries[i]? with
          | some e => n.perform a e
          | none => if p.empty == "" then idle else (.refused p.empty,a)
        | .key _ => idle
        | _ => if size == 0 then (if p.empty == "" then idle else (.refused p.empty,a)) else match c with
          | .up => if p.columns == 1 then to ((i+size-1)%size) else if i < p.columns then (.edge,a) else to (i-p.columns)
          | .down => if p.columns == 1 then to ((i+1)%size) else if size ≤ i+p.columns then (.edge,a) else to (i+p.columns)
          | .left => if p.columns == 1 then idle else if i%p.columns == 0 then (.edge,a) else to (i-1)
          | .right => if p.columns == 1 then idle else if (i+1)%p.columns == 0 || size ≤ i+1 then (.edge,a) else to (i+1)
          | .fastUp => to (i-p.jump)
          | _ => to (min (size-1) (i+p.jump))

def play (n : Nav) (a : At) (l : List Cmd) : At := l.foldl (fun a c => (n.press a c).2) a
def answers (n : Nav) (a : At) : List Cmd → List Answer
  | [] => []
  | c :: l => let (x,b) := n.press a c; x :: n.answers b l

/-- A page that the back button closes, unless a direct command takes the button. -/
def leaves (n : Nav) (name : String) : Bool := (n.page? name).any fun p => p.closes && (p.keys.lookup .back).isNone

theorem back_once (n : Nav) {a : At} {name : String} {i : Nat} {x : String × Nat} {l : List (String × Nat)}
    (h : a.stack = (name,i) :: x :: l) (ok : n.leaves name) : (n.press a .back).2.stack = x :: l := by
  unfold leaves at ok
  cases f : n.page? name with
  | none => simp [f] at ok
  | some p =>
    simp only [f,Option.any_some,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
    simp [press,h,f,ok.1,ok.2,close]

/-- If the back button closes each open page above the lowest one, one press for each of them leads to the lowest page. This holds for each state, whatever the cursors are. -/
theorem way_back (n : Nav) (upper : List (String × Nat)) (root : String × Nat) (a : At) (h : a.stack = upper ++ [root]) (ok : ∀ x ∈ upper, n.leaves x.1) :
    (n.play a (List.replicate upper.length .back)).stack = [root] := by
  induction upper generalizing a with
  | nil => simpa [play] using h
  | cons x upper ih =>
    obtain ⟨name,i⟩ := x
    have one : (n.press a .back).2.stack = upper ++ [root] := by
      cases upper with
      | nil => exact n.back_once (name := name) (i := i) (by simpa using h) (ok (name,i) (by simp))
      | cons y l => exact n.back_once (name := name) (i := i) (by simpa using h) (ok (name,i) (by simp))
    simpa [play,List.replicate_succ] using ih (n.press a .back).2 one fun x m => ok x (by simp [m])

inductive Issue where
  | twice (page : String)
  /-- An entry leads to a page that does not exist. -/
  | missing (page target : String)
  /-- No way from the roots leads to this page. -/
  | unreachable (page : String)
  /-- No way of buttons and open entries closes the page again or leads to a root. Two pages that only open and close each other are a trap too. -/
  | trap (page : String)
  /-- The page has no entries and does not say so, or a locked entry gives no reason. -/
  | unexplained (page entry : String)
  /-- A button gives no answer on this page. -/
  | silent (page : String)
  /-- A loss happens on a page that does not ask before it. -/
  | sudden (page entry : String)
  /-- A question before a loss starts on the loss, or it remembers the last row. -/
  | eager (page : String)
  /-- The player presses the button that opened the page once more and loses something. -/
  | habit (page entry : String)
  /-- A direct button causes a loss here and does something harmless on another page. -/
  | twins (button : Cmd) (loss other : String)
  deriving Repr, BEq

private def targets (p : Page) : List String := p.all.filterMap fun (_,e) => if e.locked.isSome then none else match e.does with | .go q | .turn q => some q | .act .. => none

/-- The losses that a second press of the same button can cause on a page that it has just opened. A remembered cursor can stand on each row. -/
private def again (r : Page) (c : Cmd) : List Issue :=
  let next : List Entry := match r.keys.lookup c with
    | some x => [x]
    | none => if c == .ok then (if r.remembers then r.entries else r.entries.take 1) else []
  (next.filter (·.harm)).map fun x => .habit r.name x.name

/-- Pages that open entries can reach from a list of pages. -/
def reach (n : Nav) : Nat → List String → List String
  | 0, l => l
  | k+1, l => let next := (l ++ l.flatMap fun p => ((n.page? p).map targets).getD []).eraseDups; if next.length == l.length then l else n.reach k next

/-- For each page, the most pages that the player can close from it, with the page itself as the first one. Zero means that the page never closes. The number `top` stands for a way to a root. -/
private def exits (n : Nav) : List (String × Nat) :=
  let most := n.pages.foldl (fun k p => p.all.foldl (fun k (_,e) => match e.does with | .act _ c => max k c | _ => k) k) 0
  let top := n.pages.length+most+1
  let one (known : List (String × Nat)) (p : Page) : Nat :=
    let to (q : String) : Nat := if n.roots.contains q then top else (known.lookup q).getD 0
    p.all.foldl (init := if n.leaves p.name then 1 else 0) fun k (_,e) => max k <| if e.locked.isSome then 0 else match e.does with
      | .act _ c => c
      | .turn q => to q
      | .go q => if to q == top then top else to q-1
  go one (n.pages.length*top) (n.pages.map fun p => (p.name,0))
where
  go (one : List (String × Nat) → Page → Nat) : Nat → List (String × Nat) → List (String × Nat)
    | 0, l => l
    | k+1, l => let next := n.pages.map fun p => (p.name,one l p); if next == l then l else go one k next

/-- `known` lists pages that only another state of the game opens. A root needs only an open entry that leads somewhere. -/
def issues (n : Nav) (known : List String := []) : List Issue :=
  let found := n.reach n.pages.length n.roots
  let exits := n.exits
  n.pages.flatMap fun p =>
    (if 1 < n.pages.countP (·.name == p.name) then [.twice p.name] else []) ++
    ((targets p).filterMap fun q => if (n.page? q).isNone then some (.missing p.name q) else none) ++
    (if found.contains p.name || known.contains p.name then [] else [.unreachable p.name]) ++
    (if if n.roots.contains p.name then p.all.any fun (_,e) => e.locked.isNone && match e.does with | .act _ k => 0 < k | _ => true
      else 0 < (exits.lookup p.name).getD 0 then [] else [.trap p.name]) ++
    (if p.entries.isEmpty && p.empty == "" && p.keys.isEmpty then [.unexplained p.name ""] else []) ++
    (p.all.filterMap fun (_,e) => if e.locked == some "" then some (.unexplained p.name e.name) else none) ++
    (if p.idle == "" then [.silent p.name] else []) ++
    (p.all.filterMap fun (_,e) => if e.harm && !p.asks then some (.sudden p.name e.name) else none) ++
    (if p.asks && (p.remembers || (p.entries.head?.any (·.harm))) then [.eager p.name] else []) ++
    (p.all.flatMap fun (c,e) => match e.does with
      | .go q | .turn q => ((n.page? q).map (again · c)).getD []
      | .act .. => []).eraseDups ++
    p.keys.flatMap fun (c,e) => if !e.harm then [] else n.pages.filterMap fun q =>
      if q.name != p.name && (q.keys.lookup c).any (!·.harm) then some (.twins c p.name q.name) else none

/-- The fewest presses from a state until the game has done all acts of `goal` in this order and the front page is `ends`, if you give it. The search tries the buttons in `cmds` breadth first and
keeps at most `most` states. If it reaches this number, `none` does not mean that no way exists. -/
def quickest (n : Nav) (a : At) (goal : List String) (ends : Option String := none) (cmds : List Cmd := [.up,.down,.left,.right,.fastUp,.fastDown,.ok,.back]) (most : Nat := 20000) :
    Option (List Cmd) := Id.run do
  let good (a : At) (k : Nat) : Bool := k == goal.length && ends.all fun e => (a.stack.head?.map (·.1)) == some e
  if good a 0 then return some []
  let mut seen : Std.HashSet (At × Nat) := {(a,0)}
  let mut row := #[(a,0,([] : List Cmd))]
  while !row.isEmpty do
    let mut next := #[]
    for (s,k,way) in row do
      for c in cmds do
        let (x,t) := n.press s c
        let k := match x with | .did name => if goal[k]? == some name then k+1 else k | _ => k
        if good t k then return some (c :: way).reverse
        if seen.size < most && !seen.contains (t,k) then
          seen := seen.insert (t,k)
          next := next.push (t,k,c :: way)
    row := next
  return none
end Nav

/-! ## Buttons of the device -/

/-- The name or the sign of the button for each command. A new list of the player changes all prompts. -/
abbrev Pad := List (Cmd × String)

namespace Pad
/-- The text of a prompt. Build each prompt with this function, so that no screen names a button itself. -/
def hint (p : Pad) (c : Cmd) (text : String) : String := s!"{(p.lookup c).getD "?"} {text}"
/-- Commands of a page that share a button with another command of the page or have no button. -/
def broken (p : Pad) (page : Page) (cmds : List Cmd := [.up,.down,.ok,.back]) : List Cmd :=
  let used := (cmds ++ page.keys.map (·.1)).eraseDups
  used.filter fun c => match p.lookup c with | none => true | some b => used.any fun d => d != c && p.lookup d == some b
/-- Direct commands and the back button of the page without a prompt on its screen. A prompt is a label that starts with the button. -/
def unhinted (p : Pad) (page : Page) (s : Screen) : List Cmd :=
  (page.keys.map (·.1) ++ if page.closes then [Cmd.back] else []).eraseDups.filter fun c =>
    match p.lookup c with
    | none => true
    | some b => !s.elements.any fun e => e.labels.any fun l => l.text == b || l.text.startsWith (b ++ " ")
end Pad

/-! ## Input while things move -/

/-- What a press does while a change of the picture still runs. `cut` ends the change at once and acts. `queue` keeps up to `n` presses. `drop` ignores the press. -/
inductive Policy where | cut | queue (n : Nat) | drop deriving Repr, BEq, DecidableEq

/-- The interface at a moment: the page state, the tick when its change ends, the kept presses and the number of lost ones. -/
structure Desk (S B : Type) where
  state : S
  until_ : Nat := 0
  queue : List B := []
  lost : Nat := 0
  deriving Repr, BEq

namespace Desk
variable {S B : Type} (step : S → B → S) (len : S → B → Nat)

private def drain (t : Nat) : S → Nat → List B → S × Nat × List B
  | s, u, [] => (s,u,[])
  | s, u, b :: q => if u ≤ t then drain t (step s b) (u+len s b) q else (s,u,b :: q)

/-- One press at tick `t`. `step` acts, and `len` is the length of the change that the press starts. -/
def feed (policy : Policy) (d : Desk S B) (x : Nat × B) : Desk S B :=
  let (s,u,q) := drain step len x.1 d.state d.until_ d.queue
  let now : Desk S B := {state := step (q.foldl step s) x.2, until_ := x.1+len s x.2, queue := [], lost := d.lost}
  let keep : Desk S B := {state := s, until_ := u, queue := q ++ [x.2], lost := d.lost}
  let gone : Desk S B := {state := s, until_ := u, queue := q, lost := d.lost+1}
  match policy with
  | .cut => now
  | .queue n => if u ≤ x.1 && q.isEmpty then now else if q.length < n then keep else gone
  | .drop => if u ≤ x.1 && q.isEmpty then now else gone

/-- The state when all kept presses have acted. -/
def settle (d : Desk S B) : S := d.queue.foldl step d.state
def run (policy : Policy) (d : Desk S B) (l : List (Nat × B)) : Desk S B := l.foldl (feed step len policy) d

private theorem drain_settle (t : Nat) (q : List B) (s : S) (u : Nat) :
    let r := drain step len t s u q; r.2.2.foldl step r.1 = q.foldl step s := by
  induction q generalizing s u with
  | nil => rfl
  | cons b q ih => unfold drain; split; exact ih _ _; rfl

private theorem feed_lost (policy : Policy) (d : Desk S B) (x : Nat × B) :
    d.lost ≤ (feed step len policy d x).lost ∧ ((feed step len policy d x).lost = d.lost → (feed step len policy d x).settle step = step (d.settle step) x.2) := by
  have e := drain_settle step len x.1 d.queue d.state d.until_
  simp only at e
  cases policy <;> simp only [feed] <;> (repeat' split) <;> simp_all [settle]

/-- If no press is lost, the menu ends where the same presses lead without any motion. Nothing is doubled and the order stays, at each speed of the player. -/
theorem same_end (policy : Policy) (l : List (Nat × B)) (d : Desk S B) (h : (run step len policy d l).lost = d.lost) :
    (run step len policy d l).settle step = (l.map (·.2)).foldl step (d.settle step) := by
  have grows (l : List (Nat × B)) (d : Desk S B) : d.lost ≤ (run step len policy d l).lost := by
    induction l generalizing d with
    | nil => exact Nat.le_refl _
    | cons x l ih => exact Nat.le_trans (feed_lost step len policy d x).1 (ih _)
  induction l generalizing d with
  | nil => rfl
  | cons x l ih =>
    have one := (feed_lost step len policy d x).1
    have rest := grows l (feed step len policy d x)
    change (run step len policy (feed step len policy d x) l).lost = d.lost at h
    have same : (feed step len policy d x).lost = d.lost := by omega
    show (run step len policy (feed step len policy d x) l).settle step = _
    rw [ih _ (by omega),(feed_lost step len policy d x).2 same]
    rfl

/-- A menu that cuts its motion short loses no press. -/
theorem cut_keeps (l : List (Nat × B)) (d : Desk S B) : (run step len .cut d l).lost = d.lost := by
  induction l generalizing d with
  | nil => rfl
  | cons x l ih => exact ih _
end Desk

/-! ## Time for a task -/

/-- A keystroke-level model of a practiced player, after Card, Moran and Newell (1980). `press` is the time of one press and `think` the time of one decision, in seconds. The paper measured
0.28 and 1.35 at a desktop keyboard. No source here covers gamepads, so both numbers are assumptions for them. -/
structure Player where
  press : Float := 0.28
  think : Float := 1.35
  deriving Repr

/-- The seconds of a list of presses. The player decides once before the task and once more on each new page if `reads`. `wait` gives the seconds after a press in which the menu accepts nothing.
The model knows no errors, no search in a long list and no reading time. -/
def Player.seconds (p : Player) (answers : List Answer) (reads : Bool := false) (wait : Answer → Float := fun _ => 0) : Float :=
  p.think + answers.foldl (fun s a => s + p.press + wait a + if reads && a matches .opened _ | .turned _ then p.think else 0) 0

/-! ## Answers in picture and sound -/

/-- How the interface answers one kind of press: names of a sound and of a change of the picture, and the ticks until both start. -/
structure Reply where
  kind : String
  sound : String
  picture : String
  delay : Nat
  deriving Repr, BEq

/-- Kinds of answers without a reply, with an unknown sound or a blank picture, or later than `most` ticks. A refused press must not sound like one that worked. -/
def Reply.issues (l : List Reply) (s : Style) (most : Nat) (kinds : List String := ["moved","edge","opened","turned","closed","did","refused"]) : List String :=
  kinds.filter fun k => match l.find? (·.kind == k) with
    | none => true
    | some r => (s.sound? r.sound).isNone || r.picture == "" || most < r.delay || (k == "refused" && l.any fun q => q.kind == "did" && q.sound == r.sound)

/-- The greatest number of copies of a sound of `len` ticks that play at once if one starts every `gap` ticks. -/
def piled (len gap : Nat) : Nat := (len+gap-1)/gap
theorem piled_le {len gap n : Nat} (h : 0 < gap) : piled len gap ≤ n ↔ len ≤ n*gap := by
  unfold piled
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul h,Nat.succ_mul]
  omega
end Gamelib.Menu
