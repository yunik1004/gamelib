import Gamelib.Interaction.Menu.Flow
import Gamelib.Space.Viewpoint
import Gamelib.World.Show.Number
import Gamelib.World.Show.Text
import Gamelib.World.Show.Watch

/-! One model of screens for every game: pages with texts, bars, lists and buttons whose values come from the tables of the world. A bag, a shop, a status line, a hand of cards, a log of events and a
menu of settings are all pages. Nobody copies a value into a screen, so a screen cannot show an old one.

**Rule.** `screens` opens pages, moves the cursor and turns a choice into an order such as `offer` or `wear`. It reads the order `button`, whose `what` is a button: `up`, `down`, `left`, `right`,
`fastUp`, `fastDown`, `ok`, `back` or the name of a key. The order `open` with the name of a page opens it. While a page is open, the rule writes the order `page` in each tick with the name of the
page, so that the controls, the pause and the sounds can read it. The order `answer` tells what a press did: `moved`, `edge`, `opened`, `turned`, `closed`, `did`, `refused` or `silent`.

**Picture.** `draw` gives a `Menu.Screen`, and `nav` gives a `Menu.Nav` for the same page in the same world. So all checks for contrast, length of texts, the safe area, screen readers, traps and lost
goods work for it.

Limits: upright boxes in units of a picture with a height of 1080. -/

namespace Gamelib.World.Show
open Menu (Cmd)

/-- Whose value a screen reads: the thing of the player, the thing that the page is about, the thing of the row, the thing that stands for the side of the player, or a thing with a name. -/
inductive Whose where | own | other | row | head | named (name : String) deriving Repr, BEq, DecidableEq, Inhabited

/-- One value of the tables. `text` is the text of the row, for example the name of a good. `count` is its number. `time` is the time of the world in seconds. -/
inductive Read where
  | meter (name : String) | most (name : String) | stat (name : String) | good (name : String) | fact (name : String) | tie (axis : String)
  | name | side | kind | text | count | time
  /-- A number in another form, for example `.as .short (.meter "gold")`. Names and words have no form and stay. -/
  | as (form : Form) (read : Read)
  /-- A word of the texts, for example the translation of the name of a good. -/
  | word (key : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Where the rows of a list come from.
* `goods`, `meters` and `facts` are the tables of one thing. `facts` takes the names with this start.
* `things` are all things with this state, for example the cards of a hand. `near` takes only those within some meters. `on` takes what is fixed to a thing.
* `events` are the events of these kinds from the last seconds, the newest first. With `mine` they must be about the player. Use them for offers, messages and a log.
* `words` are fixed rows. -/
inductive Rows where
  | goods (whose : Whose := .own) | meters (whose : Whose := .own) | facts (start : String) (whose : Whose := .own)
  | things (state : State) | near (state : State) (meters : Float) | on (whose : Whose := .own)
  | events (kinds : List String) (seconds : Float := 30) (mine : Bool := true)
  | words (list : List String)
  deriving Repr, BEq, Inhabited

/-- What a choice does. An order goes to the rules with the thing of `target`. Its text `what` can hold the slots `{text}` and `{count}` of the row. It closes `closes` pages after it. -/
inductive Act where
  | go (page : String) | turn (page : String)
  | order (verb : String) (what : String := "") (target : Option Whose := none) (amount : Float := 1) (closes : Nat := 0)
  deriving Repr, BEq, Inhabited

/-- A box of a page. All of them have an area `x y w h` in units. `text` and `button` take a key of the texts. Its slots get their values from `slots`, and `count` chooses the form of a number.
* `bar` shows a meter. `ring` shows how far the hold or the charge for a verb is, from the order `holding`, and nothing without one. An engine can draw it as a ring.
* `list` shows rows in `columns`. Each row is `tall` units high. `locks` names a thing, the state of it that the choice needs, and the key of the reason if it does not hold. `harm` marks a loss that
  nobody can take back. -/
inductive Widget where
  | text (key : String) (slots : List (String × Whose × Read) := []) (count : Option (Whose × Read) := none)
  | bar (meter : String) (whose : Whose := .own)
  | ring (verb : String)
  | button (key : String) (act : Act) (harm : Bool := false) (locks : Option (Whose × State × String) := none)
  | list (rows : Rows) (key : String) (slots : List (String × Whose × Read) := [("text",.row,.text),("count",.row,.count)]) (act : Option Act := none) (tall : Nat := 60) (columns : Nat := 1)
      (harm : Bool := false) (locks : Option (Whose × State × String) := none)
  deriving Repr, BEq, Inhabited

/-- A widget in its place. `face`, `ink` and `fill` are tokens of the style of the game. -/
structure Box where
  name : String
  x : Nat
  y : Nat
  w : Nat
  h : Nat
  widget : Widget
  face : String := "body"
  ink : String := "ink"
  fill : String := "plate"
  deriving Repr, BEq, Inhabited

/-- A page. `keys` are direct buttons with a name for the screen reader. `asks` marks a question before a loss. `empty` and `idle` are keys of the texts for a page without rows and for a button that
does nothing here. `while_` opens the page when this state of the player begins and closes it when the state ends, for example at a shop. A `root` page stays open until the game ends it. -/
structure Leaf where
  name : String
  boxes : List Box
  keys : List (Cmd × String × Act) := []
  asks : Bool := false
  root : Bool := false
  remembers : Bool := true
  empty : String := "empty"
  idle : String := "idle"
  while_ : Option State := none
  deriving Repr, Inhabited

/-- One row of a list with its thing. -/
structure Line where
  text : String := ""
  count : Nat := 0
  thing : Option Id := none
  deriving Repr, BEq, Inhabited

/-- What a page needs besides the world: the thing of the player, the thing that the page is about, and the events of the last time with their times. -/
structure Scene where
  own : Id
  other : Option Id := none
  log : Array (Float × Event) := #[]
  deriving Repr, Inhabited

private def whose (w : World) (s : Scene) (row : Line) : Whose → Option Id
  | .own => some s.own
  | .other => s.other
  | .row => row.thing
  | .head => (w.thing? s.own).bind fun t => w.head? t.side
  | .named n => w.find? n

/-- A value as a number. Names and words have none. -/
def number (w : World) (s : Scene) (row : Line) (x : Whose × Read) : Option Float :=
  let i := whose w s row x.1
  match x.2,i.bind w.thing? with
  | .count,_ => some row.count.real
  | .time,_ => some w.time
  | .meter n,some t => (t.meter? n).map (·.value)
  | .most n,some t => (t.meter? n).map (·.most)
  | .stat n,some _ => some (w.stat (i.getD 0) n)
  | .good n,some t => some (t.count n).real
  | .tie a,some _ => some (((w.thing? s.own).map fun o => o.tie (i.getD 0) a).getD 0)
  | _,_ => none

/-- The text of a value. A thing or a value that does not exist gives a line. -/
def value (w : World) (texts : Texts) (locale : String) (s : Scene) (row : Line) (x : Whose × Read) : String :=
  let word (n : String) : String := if texts.table.keys.contains n then texts.say locale n else n
  let (form,read) : Form × Read := match x.2 with | .as f r => (f,r) | .meter n => (.rest,.meter n) | r => (.whole,r)
  match number w s row (x.1,read),read,(whose w s row x.1).bind w.thing? with
  | some n,_,_ => form.say n
  | _,.text,_ => word row.text
  | _,.word k,_ => word k
  | _,.fact n,some t => word ((t.fact? n).getD "-")
  | _,.name,some t => word t.name
  | _,.side,some t => word t.side
  | _,.kind,some t => word t.kind
  | _,_,_ => "-"

/-- The rows of a list in this world. -/
def lines (w : World) (s : Scene) (r : Rows) : List Line :=
  let of (x : Whose) := (whose w s {} x).bind fun i => (w.thing? i).map (i,·)
  let things (l : List (Id × Thing)) : List Line := l.map fun (i,t) => {text := t.name,count := 1,thing := some i}
  match r with
  | .goods x => ((of x).map fun (i,t) => t.goods.map fun (g,n) => {text := g,count := n,thing := some i}).getD []
  | .meters x => ((of x).map fun (i,t) => t.meters.map fun (n,m) => {text := n,count := (max 0 m.value).round.toUInt64.toNat,thing := some i}).getD []
  | .facts a x => ((of x).map fun (i,t) => t.facts.filterMap fun (k,v) => if k.startsWith a then some {text := v,count := 1,thing := some i} else none).getD []
  | .things st => things (w.all.toList.filter fun (i,t) => i != s.own && st.holds w i t)
  | .near st far => match w.thing? s.own with
    | none => []
    | some o => things (w.all.toList.filter fun (i,t) => i != s.own && st.holds w i t && (t.at_ - o.at_).length ≤ far + t.reach)
  | .on x => ((of x).map fun (i,_) => things (w.all.toList.filter fun (_,t) => t.on.any (·.1 == i))).getD []
  | .events kinds seconds mine => (s.log.toList.reverse.filter fun (t,e) => w.time - t ≤ seconds && kinds.contains e.kind && (!mine || e.who == some s.own || e.whom == some s.own)).map fun (_,e) =>
      {text := e.what,count := (max 0 e.amount).round.toUInt64.toNat,thing := if e.who == some s.own then e.whom else e.who}
  | .words l => l.map fun x => {text := x,count := 1}

private def filled (what : String) (row : Line) : String := (what.replace "{text}" row.text).replace "{count}" (toString row.count)

private structure Option_ where
  box : Nat
  row : Line
  act : Act
  text : String
  harm : Bool
  locked : Option String

private def shut (w : World) (texts : Texts) (locale : String) (s : Scene) (row : Line) (l : Option (Whose × State × String)) : Option String := match l with
  | none => none
  | some (x,st,why) => if ((whose w s row x).bind fun i => (w.thing? i).map (st.holds w i)).getD false then none else some (texts.say locale why)

private def texted (w : World) (texts : Texts) (locale : String) (s : Scene) (row : Line) (key : String) (slots : List (String × Whose × Read)) (count : Option (Whose × Read) := none) : String :=
  texts.say locale key (slots.map fun (n,v) => (n,value w texts locale s row v)) (count.bind fun v => (value w texts locale s row v).toNat?)

/-- The things to choose on a page, in order. -/
private def options (w : World) (texts : Texts) (locale : String) (s : Scene) (p : Leaf) : Array Option_ :=
  p.boxes.toArray.zipIdx.flatMap fun (b,k) => match b.widget with
    | .button key act harm locks => #[⟨k,{},act,texts.say locale key,harm,shut w texts locale s {} locks⟩]
    | .list rows key slots (some act) _ _ harm locks => (lines w s rows).toArray.map fun r => ⟨k,r,act,texted w texts locale s r key slots,harm,shut w texts locale s r locks⟩
    | _ => #[]

private def does (name : String) : Act → Menu.Does
  | .go p => .go p
  | .turn p => .turn p
  | .order _ _ _ _ n => .act name n

/-- The pages as a graph for `Menu.Nav`, in this world. The name of an act is the number of the choice, or the button of a direct key. -/
def nav (w : World) (texts : Texts) (locale : String) (s : Scene) (pages : List Leaf) : Menu.Nav where
  roots := (pages.filter (·.root)).map (·.name)
  pages := pages.map fun p => {
    name := p.name
    entries := (options w texts locale s p).toList.zipIdx.map fun (o,k) => {name := o.text,does := does (toString k) o.act,harm := o.harm,locked := o.locked}
    columns := (p.boxes.findSome? fun b => match b.widget with | .list _ _ _ (some _) _ c .. => some (max 1 c) | _ => none).getD 1
    keys := p.keys.zipIdx.map fun ((c,key,a),k) => (c,{name := texts.say locale key,does := does s!"key {k}" a})
    closes := !p.root
    remembers := p.remembers
    asks := p.asks
    empty := texts.say locale p.empty
    idle := texts.say locale p.idle}

/-! ## The rule -/

/-- The open pages of one player. `log` holds the last events for lists of events. -/
structure Desk where
  at_ : Menu.At := {stack := []}
  other : Option Id := none
  log : Array (Float × Event) := #[]
  /-- The pages whose state holds. -/
  held : List String := []
  deriving Repr, Inhabited

private def command (s : String) : Cmd := match s with
  | "up" => .up | "down" => .down | "left" => .left | "right" => .right | "fastUp" => .fastUp | "fastDown" => .fastDown | "ok" => .ok | "back" => .back | s => .key s

private def chosen (w : World) (s : Scene) (row : Line) : Act → Option Order
  | .order verb what target amount _ => some {who := s.own,verb,what := filled what row,target := target.bind (whose w s row),amount}
  | _ => none

/-- Pages for the thing of each player. `seconds` is how long events stay in the log. -/
def screens (pages : List Leaf) (texts : Texts) (locale : Nat → String := fun _ => "en") (players : List Nat := [0]) (seconds : Float := 60) : Rule (List Desk) :=
  .keep "screens" (fun _ => players.map fun _ => {}) fun w desks => Id.run do
    let mut out := #[]
    let mut next := []
    for (d,n) in desks.zip players do
      let name := toString n
      let some i := w.things.findIdx? fun t => !t.gone && t.fact? "player" == some name | do next := next ++ [d]; continue
      let some t := w.thing? i | continue
      let mut d := {d with log := (d.log.filter fun (u,_) => w.time - u ≤ seconds) ++ (w.events.filter fun e => e.kind != "hit").map (w.time,·)}
      let scene (d : Desk) : Scene := {own := i,other := d.other.filter fun j => (w.thing? j).isSome,log := d.log}
      -- Pages that a state opens and closes.
      let now := pages.filterMap fun p => if p.while_.any (·.holds w i t) then some p.name else none
      for p in now do
        if !d.held.contains p then d := {d with at_ := {d.at_ with stack := (p,0) :: d.at_.stack}}
      for p in d.held do
        -- The page goes together with all pages that it opened.
        if !now.contains p then
          if let some k := d.at_.stack.findIdx? (·.1 == p) then d := {d with at_ := {d.at_ with stack := d.at_.stack.drop (k+1)}}
      d := {d with held := now}
      for o in w.orders do
        if o.who != i then continue
        let ways := nav w texts (locale n) (scene d) pages
        if o.verb == "open" then
          if (ways.page? o.what).isSome && !d.at_.stack.any (·.1 == o.what) then
            d := {d with at_ := {d.at_ with stack := (o.what,0) :: d.at_.stack},other := o.target.orElse fun _ => d.other}
            out := out.push (.order {who := i,verb := "answer",what := "opened"})
        else if o.verb == "button" then
          let some (front,_) := d.at_.stack[0]? | continue
          let some p := pages.find? (·.name == front) | continue
          let l := options w texts (locale n) (scene d) p
          -- A list can have lost rows since the last press.
          let fixed := {d.at_ with stack := match d.at_.stack with | (f,k) :: l' => (f,min k (l.size - 1)) :: l' | [] => []}
          let (a,at_) := if ways.pages.any (·.name == front) && command o.what == .back && d.at_.stack.length == 1 && !p.root then (.closed,{fixed with stack := []})
              else ways.press fixed (command o.what)
          d := {d with at_}
          out := out.push (.order {who := i,verb := "answer",what := a.kind})
          if let .did act := a then
            let (row,does) : Line × Option Act := match act.toNat? with
              | some k => (((l[k]?).map (·.row)).getD {},(l[k]?).map (·.act))
              | none => ({},((act.drop 4).toString.toNat?).bind fun k => (p.keys[k]?).map (·.2.2))
            if let some o := does.bind (chosen w (scene d) row) then out := out.push (.order o)
            -- An order can close the last page too.
            let closes := match does with | some (.order _ _ _ _ k) => k | _ => 0
            if fixed.stack.length ≤ closes && !p.root then d := {d with at_ := {d.at_ with stack := []}}
      if let (p,_) :: _ := d.at_.stack then out := out.push (.order {who := i,verb := "page",what := p,target := d.other,amount := d.at_.stack.length.real})
      next := next ++ [d]
    return (out,next)

/-! ## The picture -/

/-- Names of the tokens for the chosen row, the full part and the empty part of a bar. -/
structure Skin where
  chosen : String := "chosen"
  chosenInk : String := "chosenInk"
  full : String := "full"
  rest : String := "rest"
  back : String := "back"
  pad : Nat := 12
  deriving Repr, Inhabited

/-- The picture of a page in this world. `row` is the choice under the cursor. A long list scrolls so that the cursor stays visible. -/
def draw (w : World) (texts : Texts) (locale : String) (s : Scene) (p : Leaf) (row : Nat := 0) (skin : Skin := {}) (width : Nat := 1920) : Menu.Screen := Id.run do
  let all := options w texts locale s p
  let mut out : Array Menu.Element := #[]
  let mut order := 1
  let label (b : Box) (ink text : String) (x y w : Nat) : Menu.Label := {text,face := b.face,ink,at_ := ⟨x + skin.pad,y + skin.pad/2⟩,width := w - 2*skin.pad}
  for (b,k) in p.boxes.zipIdx do
    let own : Array (Option_ × Nat) := all.zipIdx.filter fun (o,_) => o.box == k
    match b.widget with
    | .text key slots count =>
      let text := texted w texts locale s {} key slots count
      out := out.push {name := b.name,shape := Menu.Shape.box b.x b.y b.w b.h,fill := .flat b.fill,labels := [label b b.ink text b.x b.y b.w],order}
      order := order + 1
    | .bar n x =>
      let m := ((whose w s {} x).bind w.thing?).bind (·.meter? n)
      let share : Nat := match m with | some m => min 1000 (1000*((m.value - m.least)/max 1e-9 (m.most - m.least))).round.toUInt64.toNat | none => 0
      -- Something is left as long as the bar shows it.
      let share := if share == 0 && m.any (fun m => m.least < m.value) then 10 else share
      out := out.push {name := b.name,shape := Menu.Shape.box b.x b.y b.w b.h,fill := .flat skin.rest,order,say := some s!"{texts.say locale n} {((m.map fun m => whole' m.value).getD "-")}"}
      if 0 < share then out := out.push {name := b.name ++ " full",shape := Menu.Shape.box b.x b.y ((b.w*share : Nat)/1000) b.h,fill := .flat skin.full,needed := false}
      order := order + 1
    | .ring verb =>
      if let some h := w.orders.find? fun o => o.who == s.own && o.verb == "holding" && o.what == verb then
        let share : Nat := (1000*max 0 (min 1 h.amount)).round.toUInt64.toNat
        out := out.push {name := b.name,shape := Menu.Shape.box b.x b.y b.w b.h,fill := .flat skin.rest,order,say := some s!"{texts.say locale b.name} {share/10}"}
        if 0 < share then out := out.push {name := b.name ++ " full",shape := Menu.Shape.box b.x b.y ((b.w*share : Nat)/1000) b.h,fill := .flat skin.full,needed := false}
        order := order + 1
    | .button .. =>
      for (o,i) in own do
        let on := i == row
        let labels : List Menu.Label := [label b (if on then skin.chosenInk else b.ink) o.text b.x b.y b.w]
        out := out.push {name := b.name,shape := Menu.Shape.box b.x b.y b.w b.h,fill := .flat (if on then skin.chosen else b.fill),labels,opens := some o.text,order}
        order := order + 1
    | .list rows key slots act tall columns .. =>
      let c := max 1 columns
      let texts_ := match act with
        | some _ => own.toList.map fun (x : Option_ × Nat) => (x.1.text,some x.2)
        | none => (lines w s rows).map fun r => (texted w texts locale s r key slots,none)
      let fits := max 1 (b.h/max 1 tall)
      let here := ((texts_.findIdx? fun (_,i) => i == some row).getD 0)/c
      let first := if here < fits then 0 else here + 1 - fits
      for ((t,i),j) in ((texts_.drop (first*c)).take (fits*c)).zipIdx do
        let on := i == some row
        let wide := b.w/c
        let (x,y) := (b.x + (j%c)*wide,b.y + (j/c)*tall)
        let labels : List Menu.Label := [label b (if on then skin.chosenInk else b.ink) t x y wide]
        let fill : Menu.Fill := .flat (if on then skin.chosen else b.fill)
        out := out.push {name := s!"{b.name} {first*c + j}",shape := Menu.Shape.box x y (wide - 4) (tall - 4),fill,labels,opens := i.map fun _ => s!"{first*c + j} {t}",order}
        order := order + 1
  return {name := p.name,width,back := .flat skin.back,elements := out.toList,breaks := if locale.startsWith "ja" || locale.startsWith "zh" then .letters else .spaces}

/-- The places in the picture for names and bars above things, with the part of the height that one meter fills there. Only things that the camera sees, the nearest first. -/
def plates (w : World) (v : Viewpoint) (who : State) (above : Float := 0.3) : List (Id × Float × Float × Float) :=
  let l := w.all.toList.filterMap fun (i,t) =>
    let p := t.at_ + (w.up t.at_).scale (t.reach + above)
    if t.parts.isEmpty || !who.holds w i t || !clear w v.at_ t.at_ (fun j => j == i || root w.things j == i) then none else
      (v.place? p).bind fun (x,y) => if x.abs ≤ 1 && y.abs ≤ 1 then some ((i,x,y,v.fills p 1),(t.at_ - v.at_).length) else none
  (l.mergeSort fun a b => a.2 ≤ b.2).map (·.1)

/-! ## Checks -/

/-- The verbs that the pages offer. Give them to `missing` for the controls. -/
def offered (pages : List Leaf) : List String :=
  let verb : Act → Option String | .order v .. => some v | _ => none
  (pages.flatMap fun p => (p.keys.filterMap fun (_,_,a) => verb a) ++ p.boxes.filterMap
      fun b => match b.widget with | .button _ a .. => verb a | .list _ _ _ (some a) .. => verb a | _ => none).eraseDups

private def reads (p : Leaf) : List (Whose × Read) × List Rows :=
  (p.boxes.flatMap fun b => match b.widget with
    | .text _ s c => s.map (·.2) ++ c.toList
    | .bar n x => [(x,.meter n)]
    | .list _ _ s .. => s.map (·.2)
    | _ => [],p.boxes.filterMap fun b => match b.widget with | .list r .. => some r | _ => none)

/-- Meters and goods that the thing `who` has during a run and that no page shows. `free` lists the names that the player need not see. -/
def unshown (pages : List Leaf) (reel : Array World) (who : Id) (free : List String := []) : List String := Id.run do
  let all := pages.map reads
  let sees (r : Read) := all.any fun (l,_) => l.any fun (x,y) => (x == .own) && y == r
  let has (r : Rows) := all.any fun (_,l) => l.contains r
  let mut out := []
  for w in reel do
    let some t := w.thing? who | continue
    for (m,_) in t.meters do if !free.contains m && !out.contains m && !sees (.meter m) && !has (.meters .own) then out := out ++ [m]
    for (g,_) in t.goods do if !free.contains g && !out.contains g && !sees (.good g) && !has (.goods .own) then out := out ++ [g]
  return out

/-- All faults of the pages in some moments of the game: `Menu.Screen` checks each picture in each language with the cursor on the first and the last choice, and `Menu.Nav` checks the ways between
the pages. Give moments with the longest lists, the greatest numbers and empty lists. `opened` lists the pages that an order `open` opens. A page counts as unreachable only if no moment leads to it.
-/
def faults (pages : List Leaf) (texts : Texts) (look : Menu.Look) (moments : List (World × Scene)) (opened : List String := []) (limits : Menu.Screen.Limits := {}) (skin : Skin := {})
    (width : Nat := 1920) :
    List (String × String × Menu.Screen.Issue) × List Menu.Nav.Issue :=
  let pictures := moments.flatMap fun (w,s) => texts.table.locales.flatMap fun l => pages.flatMap fun p =>
    let n := (options w texts l s p).size
    (if n ≤ 1 then [0] else [0,n-1]).flatMap fun row => ((draw w texts l s p row skin width).issues look limits).map (l,p.name,·)
  let opened : List String := opened ++ (pages.filter (·.while_.isSome)).map (·.name)
  let ways := moments.map fun (w,s) => (nav w texts ((texts.table.locales.head?).getD "en") s pages).issues opened
  -- A status line without a choice needs no way out.
  let still := (pages.filter fun p => p.root && p.keys.isEmpty && !p.boxes.any fun b => b.widget matches .button .. | .list _ _ _ (some _) ..).map (·.name)
  let ways := ways.map (·.filter fun | .trap p => !still.contains p | _ => true)
  (pictures,(ways.flatten.filter fun i => !(i matches .unreachable _) || ways.all (·.contains i)).eraseDups)

end Gamelib.World.Show
