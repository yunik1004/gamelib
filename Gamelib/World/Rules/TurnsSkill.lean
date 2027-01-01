import Gamelib.World.Rules.TurnsText

/-! Skills as data. An order with the name of a skill as its verb uses it: a person strikes, a ship fires, a player plays a card, and a guild hires. The effects are ordinary changes, so the same
skill works in a turn scene and in a world that runs on.

The order names the first target. Its `what` can hold `card/more targets/paid cards`, each a list of numbers, and everything that is missing is chosen by the rule. Its `aim` is the way from the
user to an aimed place, and its `amount` is the number X of a text.

* A skill works when the stat `act` of its user is above 0 and nothing else is in the way. The stats `bar`, `bar:NAME` and `bar:TAG` of the user close
  skills. The stat `blank` of a card or a user closes all skills that it carries.
* A target with the stat `veil` cannot be chosen by enemies. If an enemy that fits has the stat `taunt`, others cannot be chosen. A friend of the target with the stat `pull` or `pull:TAG` takes
  its place.
* With `windup` the fact `casting` of the user names the skill until it works. Whoever clears this fact stops the skill.
* With `open_`, others can answer before the skill works. It waits as a thing of the kind `link`, and a scene of answers begins. Only skills with `fast` of at least 1, and of at least the rank of
  the last link, can answer. When all have passed, the last link works first.
* A text can ask in its middle: see `Ask`. Then the event `asks` comes, and the scene waits for the order `answer`. Its `what` lists the chosen things and its `amount` is the place of the chosen word.
* Skills that come by `Act.queue` wait in line. First come those of the player whose turn it is. A player with more than one of them orders them by one `answer` with their numbers, and things that
  nobody asks for orders go by their number. Then each skill with `open_` goes onto the chain, so the last one works first, and every other skill works at once, one after the other.
* A target that has gone by then is lost. Without any target left the skill does nothing and the event `fizzled` comes. What was paid stays paid. -/

namespace Gamelib.World.Rules.Turns
open Blockout (Vec)
open Text
open Lab (Dice)

namespace Text

/-- What a use takes.
* `meter` and `goods` can take from another thing, for example from the head of the side.
* `cards` takes from `least` to `most` things that fit and lays them into a zone. With `sum`, a number over all of them must lie between both ends, for example the levels of the parts of a big
  card. With `lot` chance takes `least` of them, and nobody chooses. -/
inductive Cost where
  | meter (of : Who) (name : String) (amount : Num := 1)
  | goods (of : Who) (good : String) (amount : Num := 1)
  | cards (fits : Test) (least : Nat := 1) (most : Nat := 1) (into : String := "grave") (sum : Option (Num × Float × Float) := none) (lot : Bool := false)
  deriving Inhabited

/-- A question in the middle of a text. `who` chooses from `count.1` to `count.2` things that fit, or one of the `words`, such as the two halves of a card. In the part of the text after it, `answer`
and `answers` are the things and `Num.word` is the place of the word. Nobody is asked if there is no choice, and with too few things all of them are the answer. With `within` the question waits only
for so many seconds, and then the first answer counts. This also happens if the one who is asked is gone. With `sorts` the order of the things matters, so
the question comes also if all of them must be taken. -/
structure Ask where
  who : Who := .user
  fits : Option Test := none
  count : Num × Num := (1,1)
  words : List String := []
  within : Float := 0
  sorts : Bool := false
  deriving Inhabited

mutual
/-- An act and all acts inside of it. -/
def Act.flat : Act → List Act
  | .roll p a b => .roll p a b :: (flats a ++ flats b)
  | .if_ t a b => .if_ t a b :: (flats a ++ flats b)
  | .each g l => .each g l :: flats l
  | .times n l => .times n l :: flats l
  | .later s l => .later s l :: flats l
  | a => [a]
/-- All acts of a text. -/
def Act.flats : List Act → List Act
  | [] => []
  | a :: l => a.flat ++ flats l
end

end Text

/-- One skill. In `needs` the thing `it` is the user. In `target` it is the thing that could be a target, and in `card` the thing that carries the skill.
* `targets`: the least and the greatest number of targets. With `target := none` the skill takes none.
* `reach` is in meters between the bodies. `sight` asks for a free line.
* `then_`: further steps. Each one sees the world after the step before it. `asks` puts a question before the step with this number, and `does` is the step 0.
* `parts`: the event with this name comes before the step with this number. Then the step waits until everybody had the chance to answer, also the user. So reactions and skills with `fast` can work
  before, during and after the count of a fight. Whoever denies the link stops the rest of the text. Without other players the step waits for two ticks.
* `cool`: the amount of the meter `cool:NAME` after a use. It falls by 1 each second, or at each event `cools` of the user, such as `turn`.
* `into`: the zone of the card after the use. Empty means that it stays. Nobody can answer a skill with `hush`. `free` works also out of turn. With `learned` the user needs the stat `can:NAME`.
  `amounts` lists the numbers X that
  computer players try. -/
structure Skill where
  name : String
  does : List Act
  then_ : List (List Act) := []
  asks : List (Nat × Ask) := []
  parts : List (Nat × String) := []
  needs : Test := .yes
  card : Option Test := none
  target : Option Test := none
  targets : Nat × Nat := (1,1)
  costs : List Cost := []
  reach : Float := 1e9
  sight : Bool := false
  windup : Float := 0
  cool : Float := 0
  cools : String := ""
  into : String := ""
  open_ : Bool := false
  fast : Nat := 0
  hush : Bool := false
  free : Bool := false
  learned : Bool := false
  tags : List String := []
  amounts : List Float := [1]
  deriving Inhabited

namespace Skill

/-- The links of the chain, the last one at the end. -/
def links (w : World) : Array Id :=
  ((w.heads.filterMap fun i => (w.thing? i).bind fun t => if t.kind == "link" && !isSpent t && (t.fact? "wait").all (· == "") then some (i,t.level "place")
    else none).qsort fun a b => a.2 < b.2 || a.2 == b.2 && a.1 < b.1).map (·.1)
/-- The rank that an answer needs now, or nothing outside of a scene of answers. -/
private def rank? (w : World) (i : Id) : Option Float := (sceneOf w i).bind fun s => (w.thing? s).bind fun x =>
  if (x.fact? "turns").getD "" != "answer" then none else some (match (links w).back? with | some l => max 1 ((w.thing? l).elim 1 (·.base "rank" 1)) | none => 1)

/-- The user can use the skill, apart from cards, targets and costs. The answer names what is in the way. With `soon` it is enough that the user must choose now, for orders that are carried out
later. -/
def blocked? (s : Skill) (w : World) (i : Id) (soon : Bool := false) : Option String := match w.thing? i with
  | none => some "gone"
  | some t =>
    if !inPlay t then some "away"
    else if ((sceneOf w i).bind w.thing?).any (·.fact? "turns" == some "choice") then some "choice"
    else if !s.free && (w.stat i "act" 1 ≤ 0 && !(soon && 0 < w.stat i "asked") || 0 < w.stat i "busy") || (t.fact? "casting").any (· != "") then some "act"
    else if 0 < w.stat i "bar" || 0 < w.stat i s!"bar:{s.name}" || s.tags.any fun g => 0 < w.stat i s!"bar:{g}" then some "bar"
    else if s.learned && w.stat i s!"can:{s.name}" ≤ 0 then some "unknown"
    else if 0 < t.level s!"cool:{s.name}" then some "cool"
    else if (rank? w i).any fun r => s.fast.real < r then some "slow"
    else if !s.needs.ok w {user := i} then some "needs" else none

/-- The cards that can carry the skill. Without `card` it is the user. -/
def carriers (s : Skill) (w : World) (i : Id) : Array Id := match s.card with
  | none => if 0 < w.stat i "blank" then #[] else #[i]
  | some t => ((t.list w {user := i,mean := true}).with default).1.filter fun k => !(0 < w.stat k "blank" || 0 < w.stat k s!"bar:{s.name}")

/-- The things that the user can choose as targets. -/
def fits (s : Skill) (w : World) (i this : Id) : Array Id := match s.target with
  | none => #[]
  | some t =>
    let from_ := if ((w.thing? this).any (!·.parts.isEmpty)) then this else i
    let l := ((t.list w {user := i,this,mean := true}).with default).1.filter fun j =>
      !(0 < w.stat j "veil" && w.hostile i j) && (1e8 < s.reach || apart w from_ j ≤ s.reach) && (!s.sight || from_ == j || ((w.thing? j).any (·.parts.isEmpty)) || w.sees from_ j)
    let taunts := l.filter fun j => 0 < w.stat j "taunt" && w.hostile i j
    if taunts.isEmpty then l else l.filter fun j => taunts.contains j || !w.hostile i j

/-- Sets of `k` cards whose numbers add up to a sum between both ends, at most `most` of them. -/
private def sets (least most : Float) : Nat → List (Id × Float) → Nat → Float → List (List Id)
  | _,_,0,x => if least ≤ x && x ≤ most then [[]] else []
  | 0,_,_,_ => []
  | _,[],_,_ => []
  | fuel+1,(i,v) :: l,k+1,x =>
    let a := if most < x + v then [] else (sets least most fuel l k (x+v)).map (i :: ·)
    if 8 ≤ a.length then a else a ++ sets least most fuel l (k+1) x

/-- Pay all costs: the changes and the cards that went. `named` are cards that the player chose. -/
private def pay (s : Skill) (w : World) (c : Ctx) (named : List Id) : Option (Array Change × List Id) := Id.run do
  let c := {c with mean := true}
  let value (n : Num) (i : Id) : Float := ((n.get w {c with it := i}).with default).1
  let mut out := #[]
  let mut gone : List Id := []
  let mut spent : List (Id × String × Float) := []
  for x in s.costs do
    match x with
    | .meter of m n =>
      let some i := of.find? w c | return none
      let n := value n i
      let before := (spent.filter fun (j,k,_) => j == i && k == m).foldl (fun a (_,_,v) => a + v) 0
      if ((w.thing? i).map (·.level m)).getD 0 < n + before - 1e-9 then return none
      spent := (i,m,n) :: spent
      if n != 0 then out := out.push (.fill i m (-n))
    | .goods of g n =>
      let some i := of.find? w c | return none
      let n := Blockout.parts (value n i)
      if ((w.thing? i).map (·.count g)).getD 0 < n then return none
      if 0 < n then out := out.push (.deal [⟨some i,none,g,n⟩])
    | .cards t least most into sum lot =>
      let l := ((t.list w c).with default).1.filter fun i => !gone.contains i && i != c.this && !c.targets.contains i && movable w i into
      let want := (named.filter fun i => l.contains i && !gone.contains i).take most
      let sumOf (l : List Id) : Float := match sum with | none => 0 | some (n,_,_) => l.foldl (fun a i => a + value n i) 0
      let inside (l : List Id) : Bool := sum.all fun (_,a,b) => a ≤ sumOf l && sumOf l ≤ b
      let cheap := (l.map fun i => (i,w.stat i "worth")).qsort fun a b => a.2 < b.2 || a.2 == b.2 && a.1 < b.1
      let pick : Option (List Id) := if lot then
          (if l.size < least then none else some ((sample l least).with (w.dice s!"lot:{s.name}")).1.toList)
        else if least ≤ want.length && !want.isEmpty && inside want then some want else match sum with
        | none => if least ≤ cheap.size then some ((cheap.extract 0 least).toList.map (·.1)) else none
        | some (n,a,b) => (List.range (most + 1 - least)).findSome? fun k => (sets a b 200 (cheap.toList.map fun (i,_) => (i,value n i)) (least+k) 0).head?
      let some l := pick | return none
      gone := gone ++ l
      for i in l, k in [0:l.length] do out := out ++ lay w i into k
  return some (out,gone)

/-- What an order would do: the changes of the costs and the deed. The error names what is in the way. With `free` nobody asks if the user can act now. -/
def plan (s : Skill) (w : World) (o : Order) (soon : Bool := false) (free : Bool := false) : Except String (Array Change × Deed × Vec) := do
  if !free then if let some e := s.blocked? w o.who soon then throw e
  let lists := (o.what.splitOn "/").map ids
  let cards := s.carriers w o.who
  let this ← match s.card,(lists.getD 0 []).head? with
    | none,_ => if cards.isEmpty then throw "blank" else pure o.who
    | some _,some k => if cards.contains k then pure k else throw "card"
    | some _,none => match cards[0]? with | some k => pure k | none => throw "card"
  let want := (o.target.toList ++ lists.getD 1 []).eraseDups
  let all := s.fits w o.who this
  let targets ← if s.target.isNone then pure [] else if want.any (!all.contains ·) || want.length < s.targets.1 || s.targets.2 < want.length then throw "target" else pure want
  let targets := targets.map fun j => if !w.hostile o.who j then j else
    ((w.all.find? fun (k,u) => k != j && inPlay u && (0 < w.stat k "pull" || s.tags.any fun g => 0 < w.stat k s!"pull:{g}") && !w.hostile j k && w.hostile o.who k).map (·.1)).getD j
  let at_ := (((w.thing? o.who).map (·.at_)).getD {}) + o.aim
  let c : Ctx := {user := o.who,this,targets,given := o.amount,at_,name := s.name}
  let some (out,paid) := s.pay w c (lists.getD 2 []) | throw "cost"
  return (out,{skill := s.name,this,targets,paid},at_)

/-- The orders for this skill that the rules allow now, at most `most`. Use them for a menu and for computer players. Costs in cards are left to the rule. -/
def orders (s : Skill) (w : World) (i : Id) (most : Nat := 200) : Array Order := Id.run do
  if (s.blocked? w i true).isSome then return #[]
  let mut out := #[]
  let mut names : List (String × List (String × Float)) := []
  for k in s.carriers w i do
    if most ≤ out.size then break
    -- Equal cards of a zone give the same orders.
    if let some t := w.thing? k then
      if s.card.isSome && t.parts.isEmpty && zoneOf t != "field" && zoneOf t != "" then
        if names.contains (t.name,t.stats) then continue
        names := (t.name,t.stats) :: names
    let head := if s.card.isSome then toString k else ""
    let all := s.fits w i k
    let sets : List (List Id) := if s.target.isNone then [[]] else
      (if s.targets.1 == 0 then [[]] else []) ++ (if s.targets.1 ≤ 1 then all.toList.map ([·]) else []) ++
      (if 1 < s.targets.2 && 1 < all.size then ((List.range all.size).map fun n => ((all.toList.drop n ++ all.toList.take n).take s.targets.2)).filter (s.targets.1 ≤ ·.length) else [])
    for l in sets do
      let more := idText (l.drop 1)
      for x in s.amounts do
        let o : Order := {who := i,verb := s.name,target := l.head?,what := if more == "" then head else s!"{head}/{more}",amount := x}
        if let .ok _ := s.plan w o true then out := out.push o
  return out.extract 0 most

/-- The steps of a skill. -/
def steps (s : Skill) : List (List Act) := s.does :: s.then_
/-- It hits somebody. The stat `reflect` of the laws throws a hit back, and `mirror` all other skills. -/
def strikes (s : Skill) : Bool := (s.steps.flatMap Act.flats).any fun | .hit .. => true | _ => false
/-- Who really gets a skill: a target with the stat `mirror`, `mirror:NAME` or `mirror:TAG` throws it back to the user, once. Hits are the business of `reflect` in the laws. -/
def thrown (s : Skill) (w : World) (user : Id) (targets : List Id) : List Id := if s.strikes then targets else
  (targets.map fun j => if j != user && w.hostile user j && (0 < w.stat j "mirror" || (s.name :: s.tags).any fun g => 0 < w.stat j s!"mirror:{g}") then user else j).eraseDups

/-- All results of an order with their exact chances, as `read` sees them after all steps of the skill, for example the health of the target. Each die is followed in all its ways, so there is no
sample. `none` stands for more than `most` ways, and an order that the rules refuse has no result. Costs, answers of others, parts behind `later` and everything from the first question on do not
count. -/
def chances (s : Skill) (w : World) (o : Order) (read : World → Float) (most : Nat := 4096) : Option (List (Float × Float)) := match s.plan w o true with
  | .error _ => some []
  | .ok (_,d,at_) =>
    let c : Ctx := {user := o.who,this := d.this,targets := s.thrown w o.who d.targets,given := o.amount,at_,paid := d.paid,name := s.name}
    let play : Roll Float := do
      let mut v := w
      for (l,k) in s.steps.zipIdx do
        if s.asks.any (·.1 == k) then break
        let x := v.apply ((← carry v 16 c 1 l).map (·.2))
        v := {x with marks := w.marks ++ x.marks}
      return read v
    (outcomes play most).map fun l => (l.foldl (init := ([] : List (Float × Float))) fun out (p,x) =>
      if out.any (·.2 == x) then out.map fun (q,y) => if y == x then (q+p,y) else (q,y) else (p,x) :: out).mergeSort fun a b => a.2 ≤ b.2

/-! ### Questions and lines -/

/-- The open question for somebody: its scene. -/
def question? (w : World) (i : Id) : Option Id := (sceneOf w i).filter fun q => (w.thing? q).any (·.fact? "turns" == some "choice")
/-- All open questions. -/
def questions (w : World) : Array Id := w.heads.filter fun q => (w.thing? q).any fun t => t.fact? "turns" == some "choice" && !isSpent t

/-- What can be chosen: the things, and the least and the greatest number of them. -/
def options (a : Ask) (w : World) (c : Ctx) : Array Id × Nat × Nat := match a.fits with
  | none => (#[],0,0)
  | some t =>
    let c := {c with mean := true}
    let l := ((t.list w c).with default).1
    let n (x : Num) : Nat := min l.size (Blockout.parts ((x.get w c).with default).1)
    (l,min (n a.count.1) (n a.count.2),n a.count.2)
/-- The text of an open question and what it asks. -/
def asked? (book : List Skill) (w : World) (q : Id) : Option (Skill × Ask × Deed × Ctx) := do
  let t ← w.thing? q
  let d ← (t.fact? "deed").bind Deed.read?
  let s ← book.find? (·.name == d.skill)
  let (_,a) ← s.asks.find? (·.1 == d.step % 1000)
  some (s,a,d,{user := (ownerOf t).getD q,this := d.this,targets := d.targets,given := t.base "given" 1,at_ := t.at_,paid := d.paid,name := s.name})
/-- The links that somebody must put in order now. -/
def unsorted (w : World) (i : Id) : Array Id := (queued w).filter fun l => (w.thing? l).any fun t => t.fact? "wait" == some "yes" && ownerOf t == some i

private def ways : List Id → List (List Id)
  | [a,b] => [[a,b],[b,a]]
  | [a,b,c] => [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]]
  | l => (List.range l.length).map fun n => l.drop n ++ l.take n
/-- The orders `answer` for an open question. All single things are among them. Of larger sets, and of the ways to order more than three links, only some are. -/
def picks (book : List Skill) (w : World) (i : Id) : Array Order := match question? w i with
  | none => #[]
  | some q =>
    let of (l : List Id) (n : Nat := 0) : Order := {who := i,verb := "answer",what := idText l,amount := n.real}
    if (w.thing? q).any (·.fact? "line" == some "save") then #[of [],of [] 1] else
    if (w.thing? q).any (·.fact? "line" == some "yes") then ((ways (unsorted w i).toList).map (of ·)).toArray else
    match asked? book w q with
    | none => #[]
    | some (_,a,_,c) =>
      let (l,least,most) := options a w c
      let l := l.toList
      let some_ (k : Nat) : List (List Id) := (List.range l.length).map fun n => (l.drop n ++ l.take n).take k
      let sets := if a.sorts && 1 < most then (if least == 0 then [[]] else []) ++ (if least ≤ 1 then l.map ([·]) else []) ++ ways (l.take most) else
        (if least == 0 then [[]] else []) ++ (if least ≤ 1 && 0 < most then l.map ([·]) else []) ++ (if 1 < most then some_ most else []) ++
        if 1 < least && least < most then some_ least else []
      ((List.range (max 1 a.words.length)).flatMap fun n => sets.map (of · n)).toArray
/-- Everything that somebody can order now: answers to an open question, or skills of the book. -/
def menu (book : List Skill) (w : World) (i : Id) (most : Nat := 200) : Array Order := if (question? w i).isSome then picks book w i else book.toArray.flatMap (·.orders w i most)

/-- The changes of an order in the mean, each with its chance. Show it before the player decides. -/
def preview (s : Skill) (w : World) (o : Order) : Array (Float × Change) := match s.plan w o true with
  | .error _ => #[]
  | .ok (_,d,at_) => forecast w {user := o.who,this := d.this,targets := s.thrown w o.who d.targets,given := o.amount,at_,paid := d.paid,name := s.name} (if s.asks.any (·.1 == 0) then [] else s.does)
/-- The same for the answer to a question. -/
def consequence (book : List Skill) (w : World) (o : Order) : Array (Float × Change) := match (question? w o.who).bind (asked? book w) with
  | some (s,_,d,c) => forecast w {c with answer := ids o.what,word := (o.amount + 0.5).toUInt64.toNat} (s.steps.getD (d.step % 1000) [])
  | none => #[]

end Skill

/-- A fight of the unit that carries the skill against a unit or a player, in three parts: `before`, `count` and `after`. The owner of the target chooses units of the own field as blockers, as many as
wanted. Then the owner of the attacker puts them in order. All numbers count at the same time: the stat `force` of the attacker is shared among the blockers in this order, or hits the target if nobody
blocks, and all blockers or the target strike back. With `pierce` above 0 at the attacker, the rest goes on to the target. The tie `blocks` leads from each blocker to the attacker during the fight,
and a
unit with such a tie, or with the stat `bar:block`, cannot block. -/
def Skill.fight (name : String := "fight") : Skill :=
  let blocks : Test := .le 1 (.tie .it .this "blocks")
  { name,card := some (.mine "field"),target := some (.foe .user .it &&& .here .it)
    does := []
    parts := [(0,"before"),(2,"count"),(3,"after")]
    asks := [(1,{
                 who := .owner .target,fits := some (.same (.owner .it) (.owner .target) &&& .zone .it "field" &&& ~~~.picked .it &&& .here .it &&& .le (.stat .it "bar:block") 0 &&& ~~~.here (.tied .it
  "blocks")),
                 count := (0,99)}),
             (2,{fits := some (blocks &&& .here .it),count := (99,99),sorts := true})]
    then_ := [
      [.tie .answers .this "blocks"],
      [.if_ (.le 1 (.count (blocks &&& .here .it)))
        [.if_ (.has .this "pierce") [.split .answers (.stat .this "force") "" (some .target)] [.split .answers (.stat .this "force")],
          .hit .this (.sum (blocks &&& .here .it) (.stat .it "force"))]
        [.hit .target (.stat .this "force"),.hit .this (.stat .target "force")]],
      [.each (.all blocks) [.tie .it .this "blocks" (-1)]]] }

/-- Who can answer this player now: the other seats of the scene in their order, or everybody with the stat `answers`. -/
private def askers (w : World) (who : Id) : Array Id := match sceneOf w who with
  | some x => if ((w.thing? x).bind (·.fact? "turns")) == some "answer" then #[x] else
    let l := (seatsOf w x).filter fun i => (w.thing? i).any inPlay
    let n := (l.idxOf? who).getD 0 + 1
    l.extract n l.size ++ l.extract 0 n
  | none => (w.all.filter fun (i,t) => inPlay t && 0 < w.stat i "answers").map (·.1)
private def rankOf (s : Skill) : Float := if s.hush then 1e6 else s.fast.real

/-- Ask somebody. -/
private def ask (w : World) (i user : Id) (fits : Id → Bool) (facts : List (String × String))
    (at_ : Vec := {}) (amount : Float := 0) (latest : Float := 0) (what : String := "") : Array Change × Option Id :=
  let scene : Thing :=
    {name := "question",kind := "scene",facts := ("turns","choice") :: facts,ties := [(i,"seat",1),(user,"owner",1)],stats := [("given",amount),("until",latest)],frame := {at_}}
  let (l,old) := renew w scene fits
  (l ++ #[.event {kind := "asks",who := some i,whom := some user,at_,what},.mark {who := i,stat := "act",times := 0}],old)

/-- The use of a skill that saves a thing from its destruction, if the owner can pay for it. -/
private def save? (book : List Skill) (w : World) (owner i : Id) (name : String) : Option (Array Change × Deed × Vec) := do
  let s ← book.find? (·.name == name)
  (s.plan w {who := owner,verb := name,target := if s.target.isSome then some i else none,what := if s.card.isSome then toString i else ""} true true).toOption
private def rescue (w : World) (user owner i : Id) (name : String) : Array Change × Deed × Vec → Array Change := fun (costs,d,at_) =>
  costs ++ #[.event {kind := "rescued",who := some i,whom := some user,at_ := ((w.thing? i).map (·.at_)).getD {},what := name},.event ({d with this := i}.event owner at_ 1)]

/-- Carry out skills. The order `cancel` stops the own windup. An order that the rules do not allow gives the event `cannot` with the reason.

If a text destroys a thing whose fact `save` names a skill of the book, the owner is asked: 0 stands for yes and 1 for no. With yes the skill works, its costs are paid and the thing stays. Without
the means to pay, or with no, the thing is destroyed. Things whose owner has no seat and no stat `answers` say yes. Later steps of all texts wait for the answer. -/
def skills (book : List Skill) : Rule Unit := .of "skills" fun w => Id.run do
  let mut out : Array Change := #[]
  let mut dice := w.dice "skills"
  let mut used : List Id := []
  let mut taken : List Id := []
  -- An old link is free if no link of this chain aims at it.
  let aimed := (Skill.links w ++ queued w).toList.flatMap fun k => (((w.thing? k).bind (·.fact? "deed")).bind Deed.read?).elim [] (·.targets)
  let open_ := Skill.questions w
  for q in open_ do
    let some t := w.thing? q | continue
    let some i := (seatsOf w q)[0]? | out := out ++ retire w q; continue
    let late := 0 < t.base "until" && t.base "until" ≤ w.time + 1e-9 || (w.thing? i).all (!inPlay ·)
    if Skill.question? w i != some q && !late then continue
    let order := w.orders.find? fun o => o.verb == "answer" && o.who == i
    let want := (order.map (ids ·.what)).getD []
    let fits (l : Array Id) : Bool := want.all l.contains && want.eraseDups.length == want.length
    if t.fact? "line" == some "yes" then
      let l := (Skill.unsorted w i)
      if late || l.size ≤ 1 || !want.isEmpty && fits l then
        for k in (if late then l.toList else want), n in [1:w.things.size+1] do out := out.push (.learn k "wait" (toString n))
        out := out ++ retire w q
        continue
    else if t.fact? "line" == some "save" then
      -- The owner says whether a skill saves the thing.
      let some d := (t.fact? "deed").bind Deed.read? | out := out ++ retire w q; continue
      let user := d.targets.headD i
      if (w.thing? d.this).all fun x => !inPlay x then out := out ++ retire w q; continue
      if late || order.any fun o => o.what == "" && o.amount ≤ 1 then
        let saved := if !late && order.any (·.amount < 0.5) then save? book w i d.this d.skill else none
        out := out ++ retire w q ++ (saved.map (rescue w user i d.this d.skill)).getD (ruin w user d.this)
        continue
    else
      let some (s,a,d,c) := Skill.asked? book w q | out := out ++ retire w q; continue
      let (l,least,most) := Skill.options a w c
      let word := if late || a.words.isEmpty then 0 else (order.elim 0 (·.amount) + 0.5).toUInt64.toNat
      if late || order.isSome && fits l && least ≤ want.length && want.length ≤ most && word < max 1 a.words.length then
        let want := if late then (l.extract 0 least).toList else want
        out := out ++ retire w q ++ #[.event {kind := "answered",who := some i,whom := want.head?,what := s.name,amount := word.real},
          .event ({d with answer := some (want,word)}.event c.user c.at_ c.given)]
        continue
    if order.isSome then out := out.push (.event {kind := "cannot",who := some i,what := "answer>target"})
    out := out ++ #[.mark {who := i,stat := "asked",plus := 1},.mark {who := i,stat := "act",times := 0}]
  for o in w.orders do
    if o.verb == "cancel" then out := out.push (.learn o.who "casting" "")
    let some s := book.find? (·.name == o.verb) | continue
    if used.contains o.who then continue
    match s.plan w o with
    -- A secret order that waits for its time says nothing.
    | .error e => if e != "act" || w.stat o.who "asked" ≤ 0 then out := out.push (.event {kind := "cannot",who := some o.who,whom := o.target,what := s!"{s.name}>{e}"})
    | .ok (costs,d,at_) =>
      used := o.who :: used
      out := out ++ costs
      out := out.push (.event {kind := "used",who := some o.who,whom := d.targets.head?,at_,amount := o.amount,what := s.name})
      out := out.push (.learn o.who "used" s!"{s.name};{idText d.targets}")
      if 0 < s.cool then out := out.push (.meter o.who s!"cool:{s.name}" (some ⟨s.cool,s.cool,0⟩))
      let seats := if !s.open_ then #[] else askers w o.who
      let wait := 0 < s.windup || !seats.isEmpty
      if s.into != "" && s.card.isSome then out := out ++ lay w d.this (if wait && s.into == "field" then "play" else s.into) 999
      if 0 < s.windup then
        out := (out.push (.learn o.who "casting" s.name)).push (.later s.windup (.event ({d with step := 1000}.event o.who at_ o.amount)))
      else if !seats.isEmpty then
        let link : Thing :=
          {name := s.name,kind := "link",facts := [("skill",s.name),("deed",d.text)],stats := [("rank",rankOf s),("given",o.amount)],ties := [(o.who,"owner",1)],frame := {at_}}
        let (new,old) := renew w link fun k => !aimed.contains k && !taken.contains k
        out := out ++ new
        taken := old.toList ++ taken
        if (Skill.links w).isEmpty && ((sceneOf w o.who).bind w.thing?).all fun x => x.fact? "turns" != some "answer" then
          out := out ++ (renew w (answers seats.toList)).1
          for i in seats do out := out.push (.mark {who := i,stat := "act",times := 0})
      else out := out.push (.event (d.event o.who at_ o.amount))
  let saving := w.events.any (·.kind == "doomed") || open_.any fun q => (w.thing? q).any (·.fact? "line" == some "save")
  for e in w.events do
    if e.kind == "doomed" then
      if let (some user,some i) := (e.who,e.whom) then
        let owner := ((w.thing? i).bind (ownerOf ·)).getD i
        match save? book w owner i e.what with
        | none => out := out ++ ruin w user i
        | some x =>
          if (sceneOf w owner).isSome || 0 < w.stat owner "answers" then
            let d : Deed := {skill := e.what,this := i,targets := [user]}
            let (new,old) := ask w owner user (!taken.contains ·) [("line","save"),("deed",d.text)] e.at_ (what := e.what)
            out := out ++ new
            taken := old.toList ++ taken
          else out := out ++ rescue w user owner i e.what x
    if e.kind == "settled" then
      if let some l := (Skill.links w).back? then
        if let some t := w.thing? l then
          if let some d := Deed.read? ((t.fact? "deed").getD "") then
            out := out.push (.event (d.event ((ownerOf t).getD l) t.at_ (t.base "given" 1))) ++ retire w l
    if e.kind == "lineup" then
      if let (some d,some i) := (Deed.read? e.what,e.who) then if let some s := book.find? (·.name == d.skill) then
        let link : Thing :=
          {name := s.name,kind := "link",facts := [("skill",s.name),("deed",d.text),("wait","yes")],stats := [("rank",rankOf s),("given",e.amount)],ties := [(i,"owner",1)],frame := {at_ := e.at_}}
        let (new,old) := renew w link fun k => !aimed.contains k && !taken.contains k
        out := out ++ new
        taken := old.toList ++ taken
    if e.kind != "do" then continue
    let some d := Deed.read? e.what | continue
    let some user := e.who | continue
    let some s := book.find? (·.name == d.skill) | continue
    if (w.thing? user).isNone then continue
    if d.step == 1000 then
      if ((w.thing? user).bind (·.fact? "casting")) != some s.name || (w.thing? user).any (!inPlay ·) then
        out := out.push (.event {kind := "fizzled",who := some user,what := s.name})
        if (w.thing? d.this).any (zoneOf · == "play") then out := out ++ lay w d.this "grave"
        continue
      out := out.push (.learn user "casting" "")
    let step := d.step % 1000
    if saving && 0 < step then
      out := out.push (.event e)
      continue
    let live := d.targets.filter fun i => (w.thing? i).any (!isSpent ·)
    let targets := s.thrown w user live
    for j in live do if !targets.contains j then out := out.push (.event {kind := "reflected",who := some j,whom := some user,what := s.name})
    if (w.thing? d.this).any (zoneOf · == "play") then out := out ++ lay w d.this s.into
    if targets.isEmpty && !d.targets.isEmpty then
      out := out.push (.event {kind := "fizzled",who := some user,what := s.name})
      continue
    if d.step < 2000 then if let some (_,part) := s.parts.find? (·.1 == step) then
      out := out.push (.event {kind := part,who := some user,whom := targets.head?,at_ := e.at_,amount := e.amount,what := s.name})
      let d := {d with step := 2000+step}
      let seats := if s.hush then #[] else askers w user
      if seats.isEmpty then out := out.push (.later (2*w.tick) (.event (d.event user e.at_ e.amount)))
      else
        let link : Thing :=
          {name := s.name,kind := "link",facts := [("skill",s.name),("deed",d.text)],stats := [("rank",1),("given",e.amount)],ties := [(user,"owner",1)],frame := {at_ := e.at_}}
        let (new,old) := renew w link fun k => !aimed.contains k && !taken.contains k
        out := out ++ new
        taken := old.toList ++ taken
        if ((sceneOf w user).bind w.thing?).all fun x => x.fact? "turns" != some "answer" then
          out := out ++ (renew w (answers (seats.push user).toList)).1
          for i in seats.push user do out := out.push (.mark {who := i,stat := "act",times := 0})
      continue
    let c : Ctx := {user,name := s.name,this := d.this,targets,event := some e,given := e.amount,at_ := e.at_,paid := d.paid}
    let mut answer := d.answer
    if answer.isNone then
      if let some (_,a) := s.asks.find? (·.1 == step) then
        let (l,least,most) := Skill.options a w c
        if a.words.length ≤ 1 && (l.size ≤ least && !(a.sorts && 1 < l.size) || most == 0) then answer := some (if most == 0 then [] else l.toList,0) else
        let some who := a.who.find? w c | out := out.push (.event {kind := "fizzled",who := some user,what := s.name}); continue
        let (new,old) := ask w who user (!taken.contains ·) [("deed",d.text)] e.at_ e.amount (if 0 < a.within then w.time + a.within else 0) s.name
        out := out ++ new
        taken := old.toList ++ taken
        continue
    let (c,x) := perform w {c with answer := (answer.map (·.1)).getD [],word := (answer.map (·.2)).getD 0} (s.steps.getD step []) dice
    dice := x
    out := out ++ c
    if step < s.then_.length then out := out.push (.event ({d with step := step+1,answer := if s.asks.any (·.1 == step+1) then none else answer}.event user e.at_ e.amount))
  -- The line: one skill after the other, when nothing else works.
  let waits := queued w
  let quiet := open_.isEmpty && w.events.all fun e => !["do","lineup","settled","answered","used","doomed"].contains e.kind
  let resolve (l : Id) (t : Thing) (d : Deed) : Array Change := #[.event (d.event ((ownerOf t).getD l) t.at_ (t.base "given" 1))] ++ retire w l
  if quiet && !waits.isEmpty then
    let owner (l : Id) : Id := ((w.thing? l).bind (ownerOf ·)).getD l
    let number (l : Id) : Nat := (((w.thing? l).bind (·.fact? "wait")).bind (·.toNat?)).getD 1000000
    let first := owner (waits.getD 0 0)
    let i := match sceneOf w first with
      | some x =>
        let l := (seatsOf w x).toList
        let n := ((ids (((w.thing? x).bind (·.fact? "now")).getD "")).head?.bind l.idxOf?).getD 0
        ((l.drop n ++ l.take n).find? fun i => waits.any (owner · == i)).getD first
      | none => first
    let mine := waits.filter (owner · == i)
    let kinds := (mine.toList.map fun l => ((w.thing? l).map fun t => (t.name,t.fact? "deed")).getD default).eraseDups
    if mine.size == (Skill.unsorted w i).size && 1 < kinds.length && ((sceneOf w i).isSome || 0 < w.stat i "answers") then
      let (new,old) := ask w i i (!taken.contains ·) [("line","yes")] (what := "line")
      out := out ++ new
      taken := old.toList ++ taken
    else
      let l := mine.foldl (fun b l => if number l < number b then l else b) (mine.getD 0 0)
      if let some t := w.thing? l then if let some d := (t.fact? "deed").bind Deed.read? then
        if (book.find? (·.name == d.skill)).any (·.open_) then
          out := out ++ #[.learn l "wait" "",.meter l "place" (some ⟨w.steps.real,1e15,-1e15⟩),.event {kind := "linked",who := some i,whom := some l,what := d.skill}]
        else out := out ++ resolve l t d
  -- A chain that came from a line needs its answers.
  else if quiet && !w.heads.any fun i => (w.thing? i).any fun t => t.fact? "turns" == some "answer" && !isSpent t then
    if let some l := (Skill.links w).back? then if let some t := w.thing? l then
      let seats := askers w ((ownerOf t).getD l)
      if seats.isEmpty then
        if let some d := (t.fact? "deed").bind Deed.read? then out := out ++ resolve l t d
      else
        out := out ++ (renew w (answers seats.toList)).1
        for i in seats do out := out.push (.mark {who := i,stat := "act",times := 0})
  -- Rests after a use.
  for (t,i) in w.things.zipIdx do
    if t.gone then continue
    for (k,m) in t.meters do
      if 0 < m.value && k.startsWith "cool:" then
        if let some s := book.find? fun s => k == s!"cool:{s.name}" then
          let n : Float := if s.cools == "" then w.tick*w.pace i else (w.events.countP fun e => e.kind == s.cools && e.who == some i).real
          if n != 0 then out := out.push (.fill i k (-n))
  return out

end Gamelib.World.Rules.Turns
