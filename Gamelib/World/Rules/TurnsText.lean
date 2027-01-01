import Gamelib.World.Rule

/-! The language of skills, cards, states and reactions. This file is a tool and not a rule. A text is data: who, how much, under which condition, and what happens. `carry` turns a text into the
ordinary changes of the world, so a card can hit a person, set a ship on fire, hand over goods or call a beast, and a skill needs no turn scene to work.

Cards are things. The fact `zone` says where a card lies, and a thing without this fact is in play like everybody else. The tie `owner` names its owner. The meter `place` orders a zone: the
greatest number lies on top. The fact `open` says who knows the card: `all`, `own` for the owner, a list of numbers, or nobody. A thing without the fact is known to all.

All parts of one text see the same world. Put a part that must see the result of another one behind `Act.later`, or into the next step of a skill. -/

namespace Gamelib.World.Rules.Turns.Text
open Blockout (Vec Frame)
open Lab (Dice)

/-- Numbers of things in a text, such as `3,12`. -/
def ids (s : String) : List Id := (s.splitOn ",").filterMap (·.toNat?)
/-- Numbers as a text, `1,2`. -/
def idText (l : List Id) : String := ",".intercalate (l.map toString)
/-- A roll between 0 and 1. -/
def part (d : Dice) : Float × Dice := let (n,d) := d.roll 1000000; (n.real/1000000,d)

/-! ## Cards and zones -/

/-- The zone in which a card or a resting member lies. -/
def zoneOf (t : Thing) : String := (t.fact? "zone").getD ""
/-- It takes part in what goes on: it lies in no zone or in the zone `field`, and its health is not empty. -/
def inPlay (t : Thing) : Bool := !t.gone && (match t.fact? "zone" with | none | some "" | some "field" => true | _ => false) && (t.meter? "health").all (0 < ·.value)
/-- The thing to which the tie `owner` leads. -/
def ownerOf (t : Thing) : Option Id := (t.ties.find? fun (_,a,x) => a == "owner" && 0 < x).map (·.1)
/-- Who knows a card in this zone if nothing else is said. -/
def zoneOpen : String → String | "deck" | "prize" => "" | "hand" | "set" => "own" | _ => "all"
/-- Somebody knows what this thing is. -/
def knows (w : World) (seat card : Id) : Bool := match w.thing? card with
  | none => false
  | some t => match t.fact? "open" with
    | none | some "all" => true
    | some "" => false
    | some "own" => ownerOf t == some seat || card == seat
    | some l => (ids l).contains seat
/-- The cards of an owner in a zone, the top one first. -/
def pile (w : World) (owner : Id) (zone : String) : Array Id :=
  let l := w.things.zipIdx.filterMap fun (t,i) => if !t.gone && !t.ties.isEmpty && t.fact? "zone" == some zone && ownerOf t == some owner then some (i,t.level "place") else none
  (l.qsort fun a b => b.2 < a.2 || a.2 == b.2 && a.1 < b.1).map (·.1)
/-- Where a card goes that should go to this zone. The fact `instead:ZONE` of the card, or of its owner, names another zone. -/
def toward (w : World) (t : Thing) (zone : String) : String :=
  let other (t : Thing) : Option String := (t.fact? s!"instead:{zone}").filter (· != "")
  ((other t).orElse fun _ => ((ownerOf t).bind w.thing?).bind other).getD zone
/-- A card can go to this zone. The stats `bar:hand>`, `bar:>grave` and `bar:deck>hand` of the card, or of its owner, close a way. -/
def movable (w : World) (card : Id) (zone : String) : Bool := match w.thing? card with
  | none => false
  | some t =>
    let zone := toward w t zone
    [s!"bar:{zoneOf t}>",s!"bar:>{zone}",s!"bar:{zoneOf t}>{zone}"].all fun s => w.stat card s ≤ 0 && (ownerOf t).all fun o => w.stat o s ≤ 0
/-- Give a thing to an owner and to the side of this owner. -/
def hand (w : World) (i owner : Id) : Array Change := match w.thing? i with
  | none => #[]
  | some t => #[.side i (((w.thing? owner).map (·.side)).getD "")] ++ (t.ties.toArray.filterMap fun (j,a,x) => if a == "owner" && j != owner then some (.tie i j a (-x)) else none) ++
    if t.tie owner "owner" ≤ 0 then #[.tie i owner "owner" (1 - t.tie owner "owner")] else #[]
/-- Lay a card into a zone. `k` orders the cards of one text, and the last one lies on top. The event `moved` tells the way as `hand>grave`. The event `kept` tells that the way is closed, see
`movable`. A card with a tie `lent` goes back to this owner when it leaves the field. -/
def lay (w : World) (card : Id) (zone : String) (k : Nat := 0) (top : Bool := true) (open_ : Option String := none) : Array Change := match w.thing? card with
  | none => #[]
  | some t =>
    if !movable w card zone then #[.event {kind := "kept",who := some card,whom := ownerOf t,at_ := t.at_,what := s!"{zoneOf t}>{zone}"}] else
    let zone := toward w t zone
    let n : Float := (w.steps.real*1000 + k.real + 1)*(if top then 1 else -1)
    let lent := if zoneOf t == "field" && zone != "field" then t.ties.find? fun (_,a,x) => a == "lent" && 0 < x else none
    let back := match lent with | some (j,a,x) => (hand w card j).push (.tie card j a (-x)) | none => #[]
    back ++ #[.learn card "zone" zone,.learn card "open" (open_.getD (zoneOpen zone)),.meter card "place" (some ⟨n,1e15,-1e15⟩),
      .event {kind := "moved",who := some card,whom := (lent.map (·.1)).orElse fun _ => ownerOf t,at_ := t.at_,what := s!"{zoneOf t}>{zone}"}]
/-- A card of an owner. `stats` and `meters` say what it is on the field. -/
def card (name : String) (owner : Id) (zone : String := "deck") (stats : List (String × Float) := []) (meters : List (String × Meter) := []) (side : String := "") (place : Float := 0) : Thing where
  name
  kind := "card"
  side
  stats
  meters := ("place",⟨place,1e15,-1e15⟩) :: meters
  ties := [(owner,"owner",1)]
  facts := [("zone",zone),("open",zoneOpen zone)]

/-- A scene or a link that has done its work. It stays in the table for the next use, so long games do not fill the world with empty things. No text finds it. -/
def isSpent (t : Thing) : Bool := t.parts.isEmpty && t.fact? "zone" == some "spent"
/-- Put a scene or a link away for the next use. -/
def retire (w : World) (i : Id) : Array Change := match w.thing? i with
  | none => #[]
  | some t => #[.learn i "zone" "spent",.learn i "turns" "",.learn i "deed" "",.event {kind := "ended",who := some i,what := t.name}] ++ (t.ties.toArray.map fun (j,a,x) => .tie i j a (-x))
/-- Set up a scene or a link `t`: in an old one of the same kind and name that `free` accepts, or as a new thing. Only its facts, stats and ties change. -/
def renew (w : World) (t : Thing) (free : Id → Bool := fun _ => true) : Array Change × Option Id :=
  match w.heads.find? fun i => (w.thing? i).any (fun u => isSpent u && u.kind == t.kind && u.name == t.name) && free i with
  | none => (#[.spawn {t with meters := ("place",⟨w.steps.real,1e15,-1e15⟩) :: t.meters}],none)
  | some i =>
    let old := ((w.thing? i).map (·.facts)).getD []
    (#[.learn i "zone" "",.meter i "place" (some ⟨w.steps.real,1e15,-1e15⟩)] ++ (old.toArray.filterMap fun (k,_) => if k == "zone" || t.facts.any (·.1 == k) then none else some (.learn i k "")) ++
      (t.facts.toArray.map fun (k,v) => .learn i k v) ++ (t.stats.toArray.map fun (k,v) => .stat i k (some v)) ++
          t.ties.toArray.map fun (j,a,x) => .tie i j a (x - ((w.thing? i).map (·.tie j a)).getD 0),some i)

/-- Links that do not lie on the chain yet: skills in a line, see `Act.queue`. -/
def queued (w : World) : Array Id := w.heads.filter fun i => (w.thing? i).any fun t => t.kind == "link" && !isSpent t && (t.fact? "wait").any (· != "")

/-- The newest turn scene in which a thing has a seat. -/
def sceneOf (w : World) (i : Id) : Option Id :=
  ((w.heads.foldl (init := (none : Option (Id × Float))) fun best s => match w.things[s]?,w.things[i]? with
    | some x,some t =>
      if x.gone || (x.fact? "turns").all (· == "") || isSpent x || !(0 < x.tie i "seat" || 0 < t.tie s "seat") then best else
      let n := x.level "place"
      if best.all (·.2 ≤ n) then some (s,n) else best
    | _,_ => best)).map (·.1)
/-- The things with a seat in a scene, in the order of their seats. -/
def seatsOf (w : World) (s : Id) : Array Id := match w.thing? s with
  | none => #[]
  | some x =>
    let l := w.things.zipIdx.filterMap fun (t,i) => if t.gone then none else
      let n := x.tie i "seat"; let n := if 0 < n then n else if t.ties.isEmpty then 0 else t.tie s "seat"
      if 0 < n then some (i,n) else none
    (l.qsort fun a b => a.2 < b.2 || a.2 == b.2 && a.1 < b.1).map (·.1)

/-- The part of a body that other bodies hide from somebody, from 0 to 1. It looks at the middle, the top, the feet and both sides, so it works on any land. -/
def coverOf (w : World) (i j : Id) : Float := match w.thing? i,w.thing? j with
  | some a,some b =>
    if b.parts.isEmpty || a.parts.isEmpty then 0 else
    let up := w.up b.at_
    let way := (level up (b.at_ - a.at_)).unitOr b.frame.ex
    let side := (up.cross way).scale (0.6*b.parts.foldl (fun m p => max m p.shape.thin) 0/2)
    let high := (b.at_ - b.foot).dot up
    let skip := fun k => k == i || k == j || root w.things k == i || root w.things k == j
    let spots : List Vec := [b.at_,b.at_ + up.scale (0.8*min high b.reach),b.foot + up.scale (0.1*high),b.at_ + side,b.at_ - side]
    let hidden := spots.countP fun p => let d := p - a.at_; let n := d.length; 1e-6 < n && (w.ray a.at_ (d.scale (1/n)) n skip).isSome
    hidden.real/5
  | _,_ => 0
/-- Meters between two bodies. A thing without a body is next to everything. -/
def apart (w : World) (i j : Id) : Float := match w.thing? i,w.thing? j with
  | some a,some b => if a.parts.isEmpty || b.parts.isEmpty then 0 else max 0 ((a.at_ - b.at_).length - a.reach - b.reach)
  | _,_ => 0

/-! ## The language -/

/-- A thing that a text names.
* `user` acts. `this` is the card, the unit or the thing that carries the text. Without a card it is the user.
* `target` is the first chosen target, and `chosen` counts from 0. `it` is the thing that a test or a number looks at.
* `cause` and `whom` are the two things of the event that started the text.
* `answer` is the first thing that somebody chose for this part of the text, see `Ask`.
* `owner` is the owner of a thing, or the thing itself. `head` stands for its side. `scene` is its turn scene. -/
inductive Who where
  | user | this | target | it | cause | whom | answer
  | chosen (k : Nat)
  | owner (of : Who)
  | head (of : Who)
  | scene (of : Who)
  /-- The thing to which a tie of this axis leads. -/
  | tied (of : Who) (axis : String)
  | named (name : String)
  deriving Repr, BEq, Inhabited

mutual
/-- An amount. `given` is the amount of the order or of the event that started the text. -/
inductive Num where
  | lit (x : Float)
  | given
  /-- The place of the word that somebody chose, counted from 0, see `Ask`. -/
  | word
  | stat (of : Who) (name : String) (other : Float := 0)
  | level (of : Who) (meter : String)
  | most (of : Who) (meter : String)
  | goods (of : Who) (good : String)
  | tie (of to_ : Who) (axis : String)
  /-- The stat without marks, for a change that lasts. -/
  | base (of : Who) (name : String) (other : Float := 0)
  /-- The factor on a hit of this kind that the thing takes now. Above 1 it is weak against it. -/
  | takes (of : Who) (kind : String)
  /-- How many things with this tie to `of` fit, for example the units in a lane by the tie `room`. -/
  | into (of : Who) (axis : String) (t : Test)
  /-- Meters between two bodies, and the hidden part of the second one. -/
  | far (a b : Who)
  | cover (a b : Who)
  /-- How many things fit, and the sum of a number over them. In both, `it` is the thing that is looked at. -/
  | count (t : Test)
  | sum (t : Test) (n : Num)
  /-- A die with so many sides, and the good dice among `n` with this chance. -/
  | die (sides : Nat)
  | pool (n chance : Num)
  /-- One of these numbers by chance. Write a number twice to make it twice as likely. -/
  | among (l : List Num)
  /-- How many different names the things have that fit. -/
  | names (t : Test)
  | pick (t : Test) (a b : Num)
  | add (a b : Num) | sub (a b : Num) | mul (a b : Num) | div (a b : Num) | min (a b : Num) | max (a b : Num)
  | floor (a : Num)
/-- A condition. Join conditions with `&&&`, `|||` and `~~~`. -/
inductive Test where
  | yes
  | le (a b : Num)
  | same (a b : Who)
  | foe (a b : Who)
  /-- Both are of the same side. -/
  | friend (a b : Who)
  | kind (of : Who) (k : String)
  | name (of : Who) (n : String)
  | side (of : Who) (s : String)
  | fact (of : Who) (fact value : String)
  | zone (of : Who) (z : String)
  /-- It is in play and has health. -/
  | here (of : Who)
  | body (of : Who)
  | sees (a b : Who)
  /-- Both have a seat in the same turn scene. -/
  | seated (a b : Who)
  /-- What the event says. `hand>` and `>grave` ask for one end of a way. -/
  | says (s : String)
  /-- It went to pay the cost, it is one of the targets, or somebody chose it for this part. -/
  | paid (of : Who)
  | picked (of : Who)
  | answered (of : Who)
  | and (a b : Test) | or (a b : Test) | not (a : Test)
end
instance : Inhabited Num := ⟨.lit 0⟩
instance : Inhabited Test := ⟨.yes⟩
instance : Coe Float Num := ⟨.lit⟩
instance : OfNat Num n := ⟨.lit (.ofNat n)⟩
instance : OfScientific Num := ⟨fun m s e => .lit (.ofScientific m s e)⟩
instance : Add Num := ⟨.add⟩
instance : Sub Num := ⟨.sub⟩
instance : Mul Num := ⟨.mul⟩
instance : Div Num := ⟨.div⟩
instance : Neg Num := ⟨fun a => .sub 0 a⟩
instance : AndOp Test := ⟨.and⟩
instance : OrOp Test := ⟨.or⟩
instance : Complement Test := ⟨.not⟩
/-- A thing has at least this much of a stat or of a meter. -/
def Test.has (of : Who) (stat : String) (least : Float := 1e-6) : Test := .le least (.stat of stat)
/-- Somebody has at least so much of a meter. -/
def Test.holds (of : Who) (meter : String) (least : Float := 1e-6) : Test := .le least (.level of meter)
/-- `it` lies in this zone and has the same owner as the user. -/
def Test.mine (zone : String) : Test := .same (.owner .it) (.owner .user) &&& .zone .it zone

/-- The things on which a part of a text works. -/
inductive Group where
  | one (w : Who)
  | targets
  /-- All things that went to pay the cost, and all that somebody chose for this part, see `Ask`. -/
  | paid
  | answers
  | all (t : Test)
  /-- So many things that fit, by chance, and the ones with the greatest number first. Equal ones go by their number. -/
  | some_ (n : Num) (t : Test)
  | best (n : Num) (by_ : Num) (t : Test)
  /-- So many things by chance, each with its own weight, for example the rare cards of a reward with a small one. A weight of 0 never comes. -/
  | lots (n : Num) (weight : Num) (t : Test)
  deriving Inhabited
instance : Coe Who Group := ⟨.one⟩
/-- Short names for one thing, as in `.hit .target 5`. -/
def Group.user : Group := .one .user
/-- The card, or the user without a card. -/
def Group.this : Group := .one .this
/-- The first target. -/
def Group.target : Group := .one .target
/-- Who did what the event tells. -/
def Group.cause : Group := .one .cause
/-- To whom it was done. -/
def Group.whom : Group := .one .whom
/-- The thing that a test or an `each` looks at. -/
def Group.it : Group := .one .it

/-- One part of a text. In the numbers, `it` is each thing on which the part works.
* `hit` takes `amount`. The stats `power` and `power:kind` of the user multiply it, and the laws do the rest with `take` and `take:kind`. `knock` and `lift` are speeds for a body of 70 kilograms.
  The hit comes from the place of the user, so the target can guard, parry or dodge it by the laws. `round` comes from all sides, `breaks` goes through a guard, and `spare` leaves one point.
  As long as the meter `doll` of the target is not empty, it takes the whole hit, and no state of an enemy reaches the target.
* `split` shares one hit among some things in their order. Each one gets what its health needs, and the rest goes to `rest`, or to the last one. A thing that takes no harm holds all the rest back.
* `fill` changes a meter that the thing has. The stat `more:METER` of the thing is a factor on what it gains, so `more:health` at 0 stops healing. `give` also makes the meter, for example for a
  state such as `poison`, and the tie with the same name remembers who gave it. `cure` takes the meter away.
* `mark` changes a stat for the next tick only. Use a state for a longer time. `stat` changes the own stat for good: a level, or a learned skill with the stat `can:NAME`.
* `limit` changes the ends of a meter, for example the greatest health. `cool` lets a skill rest. Without a name it is the last skill that the thing used.
* `become` gives a thing all stats of another one but those in `keep`: its speed, its weaknesses and its skills `can:NAME`. With `body` it gets the body and the mass too. The fact `form` names the
  other one. `revert` brings the own stats and the own body back.
  `evolve` changes a thing for good into `into`: its stats, its body if it has one, and its meters, which keep their part of the full value.
* `deal` moves goods. Without a giver they are new, and without a taker they are gone.
* `move` lays cards into a zone. `draw` takes cards from the top of a zone. If they run out, the cards of `refill` are shuffled and go under it. The event `short` tells each missing card.
* `turnUp` lays cards from the deck of `of` into `into` until it has laid `n`, or until one fits `stop`. Then all of them go to `away`, and the event `stopped` comes.
* `spawn` adds things near somebody, with the side of the user, a tie `owner` to them and a seat in their turn scene. `copy` makes new cards after old ones.
* `destroy` asks the owner first if the fact `save` of the thing names a skill, see `skills`. Else it lays a card into the zone `grave`, and empties the health of everything else. The stat `sturdy`
  of the thing stops it if an enemy does it, and a point of the meter `save` is paid in its
  place.
* `seize` gives things to the side and the owner of somebody, and `release` gives them back. `leap` puts things at the aimed place, or beside somebody at `offset`. `shove` changes the speed away
  from the user.
* `order` lets things give an order. `use` lets somebody use a skill at once and for free, with the same targets, or with the group `at_`. `card` is the thing that carries the skill.
* `queue` is a `use` that waits in line. So a trigger can join a chain, and a player chooses the order of triggers that happen together. See `skills`.
* `ask` opens a scene in which these things can answer. `deny` takes links out of a chain, and `retarget` gives them other targets. `hurry` moves somebody to the front of the turns, or to the end.
  `again` gives one more turn after this one. `mimic` lets somebody use the last skill of another one, for free and at the same targets, or at the group `at_`.
* `area` fills a place around a thing, or around the aimed place, for some seconds.
* `roll` and `if_` choose a part of the text. `each` runs a part for each thing as the target, and `times` runs it again and again with new dice. `later` waits, and at least for one tick. `run` is
  a part that the caller writes as a function. -/
inductive Act where
  | hit (on : Group) (amount : Num) (kind : String := "") (knock lift : Float := 0) (spare breaks : Bool := false) (round : Bool := false)
  | fill (on : Group) (meter : String) (amount : Num)
  | give (on : Group) (state : String) (amount : Num := 1) (most : Float := 99) (least : Float := 0)
  | cure (on : Group) (state : String)
  | learn (on : Group) (fact value : String)
  | stat (on : Group) (stat : String) (value : Num)
  | limit (on : Group) (meter : String) (least most : Option Num := none)
  | cool (on : Group) (amount : Num) (skill : String := "")
  | become (on : Group) (like : Who) (keep : List String := []) (body : Bool := false)
  | revert (on : Group)
  | evolve (on : Group) (into : Thing)
  | mark (on : Group) (stat : String) (times : Num := 1) (plus : Num := 0)
  | deal (from_ to_ : Option Who) (good : String) (count : Num := 1)
  | tie (on : Group) (to_ : Who) (axis : String) (amount : Num := 1)
  | move (on : Group) (zone : String) (top : Bool := true) (open_ : Option String := none)
  | show_ (on : Group) (to_ : Who)
  | draw (of : Who) (n : Num := 1) (from_ : String := "deck") (into : String := "hand") (refill : Option String := none)
  | shuffle (of : Who) (zone : String := "deck")
  | turnUp (of : Who) (n : Num) (stop : Test) (into away : String) (from_ : String := "deck")
  | spawn (t : Thing) (by_ : Who := .user) (offset : Vec := ⟨1.5,0,0⟩) (n : Num := 1)
  | copy (on : Group) (to_ : Who) (zone : String)
  | remove (on : Group)
  | destroy (on : Group)
  | seize (on : Group) (for_ : Who := .user)
  | release (on : Group)
  | leap (on : Group) (by_ : Option Who := none) (offset : Vec := {})
  | shove (on : Group) (speed : Num) (lift : Float := 0)
  | order (on : Group) (verb : String) (target : Option Who := none) (what : String := "")
  | use (who : Who) (skill : String) (at_ : Option Group := none) (amount : Num := 1) (card : Who := .this)
  | queue (who : Who) (skill : String) (at_ : Option Group := none) (amount : Num := 1) (card : Who := .this)
  | event (kind : String) (who : Option Who := some .user) (whom : Option Who := none) (amount : Num := 0) (what : String := "")
  | area (a : Area) (at_ : Option Who := none) (seconds : Float := 1)
  | ask (who : Group)
  | deny (on : Group)
  | retarget (on : Group) (to_ : Group)
  | split (on : Group) (amount : Num) (kind : String := "") (rest : Option Who := none)
  | hurry (on : Group) (front : Bool := true)
  | again (on : Group)
  | mimic (who : Who) (of : Who) (at_ : Option Group := none)
  | roll (chance : Num) (good bad : List Act)
  | if_ (t : Test) (yes no : List Act)
  | each (g : Group) (does : List Act)
  | times (n : Num) (does : List Act)
  | later (seconds : Float) (does : List Act)
  | run (f : World → Id → List Id → Array Change)
  deriving Inhabited

/-- What a text knows when it works. `at_` is the aimed place of the world. With `mean`, each die counts with its mean, so computer players can weigh a text without a roll. -/
structure Ctx where
  user : Id
  this : Id := user
  targets : List Id := []
  event : Option Event := none
  given : Float := 1
  at_ : Vec := {}
  paid : List Id := []
  /-- What somebody chose for this part: things, and the place of a word. -/
  answer : List Id := []
  word : Nat := 0
  it : Id := user
  /-- The name of the skill or the reaction, for `Hit.cause`. -/
  name : String := ""
  mean : Bool := false
  deriving Repr, Inhabited

/-! ## Reading -/

/-- The thing that a word means now. -/
def Who.find? (w : World) (c : Ctx) : Who → Option Id
  | .user => some c.user
  | .this => some c.this
  | .target => c.targets.head?
  | .it => some c.it
  | .cause => c.event.bind (·.who)
  | .whom => c.event.bind (·.whom)
  | .answer => c.answer.head?
  | .chosen k => c.targets[k]?
  | .owner x => (x.find? w c).map fun i => ((w.thing? i).bind (ownerOf ·)).getD i
  | .head x => (x.find? w c).bind fun i => (w.thing? i).bind fun t => w.head? t.side
  | .scene x => (x.find? w c).bind (sceneOf w)
  | .tied x axis => (x.find? w c).bind fun i => (w.thing? i).bind fun t => (t.ties.find? fun (_,a,v) => a == axis && 0 < v).map (·.1)
  | .named n => w.find? n
@[inline] private def see (w : World) (c : Ctx) (x : Who) : Option Thing := (x.find? w c).bind w.thing?
/-- A text of an event fits a word. `hand>` and `>grave` ask for one end of a way. -/
def says? (what s : String) : Bool := what == s || s.length > 1 && (s.startsWith ">" && what.endsWith s || s.endsWith ">" && what.startsWith s)

/-- What decides in a calculation: dice, or with `scripted` the answers on a tape. `asks` holds the chances of the first question after the end of the tape, see `outcomes`. -/
structure Luck where
  dice : Dice := default
  scripted : Bool := false
  tape : List Nat := []
  asks : Option (List Float) := none
  deriving Inhabited
/-- A calculation that can throw dice. -/
abbrev Roll := StateM Luck
/-- Calculate with these dice. -/
def Roll.with (r : Roll α) (d : Dice) : α × Dice := let (x,l) := r.run {dice := d}; (x,l.dice)
private def tape (chances : List Float) : Roll Nat := modifyGet fun l => match l.tape with
  | k :: rest => (k,{l with tape := rest})
  | [] => (0,if l.asks.isSome then l else {l with asks := some chances})
/-- A number below `n`. -/
def dieRoll (n : Nat) : Roll Nat := do if (← get).scripted then tape (List.replicate n (1/n.real)) else modifyGet fun l => let (k,d) := l.dice.roll n; (k,{l with dice := d})
/-- True with this chance. -/
def coin (p : Float) : Roll Bool := do
  let p := max 0 (min 1 p)
  if (← get).scripted then return (← tape [p,1-p]) == 0 else modifyGet fun l => let (x,d) := part l.dice; (x < p,{l with dice := d})
/-- All results of a calculation with their chances, which add up to 1. Each way through the dice counts on its own, and nothing is drawn by lot. The answer is `none` if there are more than `most`
ways. -/
def outcomes (r : Roll α) (most : Nat := 4096) : Option (List (Float × α)) := Id.run do
  let mut out := []
  let mut todo : List (List Nat × Float) := [([],1)]
  for _ in [0:2*most] do
    let (t,p) :: rest := todo | return some out.reverse
    todo := rest
    let (x,l) := r.run {scripted := true,tape := t}
    match l.asks with
    | none => out := (p,x) :: out
    | some chances => todo := (chances.zipIdx.filterMap fun (q,k) => if q ≤ 0 then none else some (t ++ [k],p*q)) ++ todo
  return none
/-- One place of a list of weights by chance. -/
def weigh (l : List Float) : Roll Nat := do
  let all := l.foldl (fun a x => a + max 0 x) 0
  if all ≤ 0 then return l.length
  let l := l.map fun x => max 0 x/all
  if (← get).scripted then tape l else
    let (x,d) := part (← get).dice
    modify ({· with dice := d})
    let (k,_) := l.zipIdx.foldl (init := ((none : Option Nat),x)) fun (k,x) (p,i) => if k.isSome then (k,x) else if x < p then (some i,x) else (none,x - p)
    return k.getD ((l.zipIdx.findSome? fun (p,i) => if 0 < p then some i else none).getD 0)
/-- The factor on a hit of this kind at a thing. -/
def factor (w : World) (i : Id) (kind : String) : Float := w.stat i "take" 1*if kind == "" then 1 else w.stat i s!"take:{kind}" 1

mutual
/-- The value of a number. -/
def Num.get (w : World) (c : Ctx) : Num → Roll Float
  | .lit x => pure x
  | .given => pure c.given
  | .word => pure c.word.real
  | .names t => do
    let mut l : List String := []
    for (x,i) in w.things.zipIdx do if !x.gone && !isSpent x && !l.contains x.name then if ← t.get w {c with it := i} then l := x.name :: l
    return l.length.real
  | .among l => do
    let l ← Num.all w c l
    if l.isEmpty then return 0
    if c.mean then return l.foldl (·+·) 0/l.length.real
    return l.getD (← dieRoll l.length) 0
  | .stat x n o => pure (((x.find? w c).map fun i => w.stat i n o).getD 0)
  | .level x m => pure (((see w c x).map (·.level m)).getD 0)
  | .most x m => pure ((((see w c x).bind (·.meter? m)).map (·.most)).getD 0)
  | .goods x g => pure <| match see w c x with | some t => (t.count g).real | none => 0
  | .tie x y a => pure <| match see w c x,y.find? w c with | some t,some j => t.tie j a | _,_ => 0
  | .base x n o => pure <| match see w c x with | some t => t.base n o | none => 0
  | .takes x k => pure (((x.find? w c).map (factor w · k)).getD 0)
  | .into x a t => do
    let some j := x.find? w c | return 0
    let mut n : Float := 0
    for (x,i) in w.things.zipIdx do if !x.gone && 0 < x.tie j a then if ← t.get w {c with it := i} then n := n + 1
    return n
  | .far x y => pure <| match x.find? w c,y.find? w c with | some i,some j => apart w i j | _,_ => 1e9
  | .cover x y => pure <| match x.find? w c,y.find? w c with | some i,some j => coverOf w i j | _,_ => 0
  | .count t => do
    let mut n : Float := 0
    for (x,i) in w.things.zipIdx do if !x.gone && !isSpent x then if ← t.get w {c with it := i} then n := n + 1
    return n
  | .sum t a => do
    let mut n : Float := 0
    for (x,i) in w.things.zipIdx do if !x.gone && !isSpent x then if ← t.get w {c with it := i} then n := n + (← a.get w {c with it := i})
    return n
  | .die s => if c.mean then pure ((s.real + 1)/2) else return (← dieRoll s).real + 1
  | .pool n p => do
    let n ← n.get w c
    let p ← p.get w c
    if c.mean then return max 0 n*p
    let mut k : Float := 0
    for _ in [0:Blockout.parts (n - 1e-6) 1000] do
      if ← coin p then k := k + 1
    return k
  | .pick t a b => do if ← t.get w c then a.get w c else b.get w c
  | .add a b => return (← a.get w c) + (← b.get w c)
  | .sub a b => return (← a.get w c) - (← b.get w c)
  | .mul a b => return (← a.get w c)*(← b.get w c)
  | .div a b => do let y ← b.get w c; if y == 0 then return 0 else return (← a.get w c)/y
  | .min a b => return min (← a.get w c) (← b.get w c)
  | .max a b => return max (← a.get w c) (← b.get w c)
  | .floor a => return (← a.get w c).floor
/-- The values of a list of numbers. -/
def Num.all (w : World) (c : Ctx) : List Num → Roll (List Float)
  | [] => pure []
  | a :: l => return (← a.get w c) :: (← Num.all w c l)
/-- A condition holds. -/
def Test.get (w : World) (c : Ctx) : Test → Roll Bool
  | .yes => pure true
  | .le a b => return (← a.get w c) ≤ (← b.get w c)
  | .same x y => pure <| match x.find? w c,y.find? w c with | some i,some j => i == j | _,_ => false
  | .foe x y => pure <| match x.find? w c,y.find? w c with | some i,some j => w.hostile i j | _,_ => false
  | .friend x y => pure <| match see w c x,see w c y with | some a,some b => a.side == b.side | _,_ => false
  | .kind x k => pure ((see w c x).any (·.kind == k))
  | .name x n => pure ((see w c x).any (·.name == n))
  | .side x s => pure ((see w c x).any (·.side == s))
  | .fact x k v => pure ((see w c x).any fun t => (t.fact? k).getD "" == v)
  | .zone x z => pure ((see w c x).any (zoneOf · == z))
  | .here x => pure ((see w c x).any inPlay)
  | .body x => pure ((see w c x).any (!·.parts.isEmpty))
  | .sees x y => pure <| match x.find? w c,y.find? w c with | some i,some j => ((w.thing? i).any (·.parts.isEmpty)) || ((w.thing? j).any (·.parts.isEmpty)) || w.sees i j | _,_ => false
  | .seated x y => pure <| match (x.find? w c).bind (sceneOf w),(y.find? w c).bind (sceneOf w) with | some s,some r => s == r | _,_ => false
  | .says s => pure (c.event.any (says? ·.what s))
  | .paid x => pure ((x.find? w c).any c.paid.contains)
  | .picked x => pure ((x.find? w c).any c.targets.contains)
  | .answered x => pure ((x.find? w c).any c.answer.contains)
  | .and a b => do if ← a.get w c then b.get w c else return false
  | .or a b => do if ← a.get w c then return true else b.get w c
  | .not a => return !(← a.get w c)
end

/-- Test without dice. -/
def Test.ok (t : Test) (w : World) (c : Ctx) : Bool := (t.get w {c with mean := true} default).1

/-- All things that fit. -/
def Test.list (t : Test) (w : World) (c : Ctx) : Roll (Array Id) := do
  let mut out := #[]
  for (x,i) in w.things.zipIdx do if !x.gone && !isSpent x then if ← t.get w {c with it := i} then out := out.push i
  return out

/-- The first `n` of a shuffled list. -/
def sample (l : Array Id) (n : Nat) : Roll (Array Id) := do
  let mut l := l
  for k in [0:min n l.size] do
    let j ← dieRoll (l.size - k)
    l := l.swapIfInBounds k (k+j)
  return l.extract 0 n

private def whole (x : Float) : Nat := Blockout.parts (x.floor) 100000

/-- The things of a group now. -/
def Group.get (w : World) (c : Ctx) : Group → Roll (Array Id)
  | .one x => pure (x.find? w c).toArray
  | .targets => pure c.targets.toArray
  | .paid => pure c.paid.toArray
  | .answers => pure c.answer.toArray
  | .all t => t.list w c
  | .some_ n t => do sample (← t.list w c) (whole (← n.get w c))
  | .best n by_ t => do
    let mut l := #[]
    for i in ← t.list w c do l := l.push (i,← by_.get w {c with it := i})
    return ((l.qsort fun a b => b.2 < a.2 || a.2 == b.2 && a.1 < b.1).map (·.1)).extract 0 (whole (← n.get w c))
  | .lots n weight t => do
    let mut l : List (Id × Float) := []
    for i in ← t.list w c do
      let x ← weight.get w {c with it := i}
      if 0 < x then l := (i,x) :: l
    l := l.reverse
    let mut out := #[]
    for _ in [0:whole (← n.get w c)] do
      if let some (i,_) := l[← weigh (l.map (·.2))]? then
        out := out.push i
        l := l.filter (·.1 != i)
    return out

/-! ## Carrying out -/

/-- The text of an act that a rule starts: the skill, its step, the card, the targets and what was paid. Players write orders, and only rules write the event `do` with this text. -/
structure Deed where
  skill : String
  step : Nat := 0
  this : Id
  targets : List Id := []
  paid : List Id := []
  /-- The answer to the question of this step: things, and the place of a word. -/
  answer : Option (List Id × Nat) := none
  deriving Repr, BEq, Inhabited
/-- A deed as the text of the event `do`. -/
def Deed.text (d : Deed) : String :=
  ";".intercalate ([d.skill,toString d.step,toString d.this,idText d.targets,idText d.paid] ++ match d.answer with | some (l,n) => [idText l,toString n] | none => [])
/-- The deed of a text. -/
def Deed.read? (s : String) : Option Deed := match s.splitOn ";" with
  | skill :: step :: this :: targets :: paid :: rest => do
    some ⟨skill,← step.toNat?,← this.toNat?,ids targets,ids paid,match rest with | [l,n] => some (ids l,n.toNat?.getD 0) | _ => none⟩
  | _ => none
/-- The event that lets a skill work at once. -/
def Deed.event (d : Deed) (user : Id) (at_ : Vec) (amount : Float) : Event := {kind := "do",who := some user,whom := d.targets.head?,at_,amount,what := d.text}

/-- A scene in which these things can answer, one after the other, until all of them pass. -/
def answers (seats : List Id) (speed : Float := 1) : Thing :=
  {name := "answers",kind := "scene",facts := [("turns","answer"),("now","new")],ties := seats.zipIdx.map fun (i,k) => (i,"seat",k.real + 1),stats := [("speed",speed)]}

/-- Stats as a text that loses nothing. -/
private def statText (l : List (String × Float)) : String := ";".intercalate (l.map fun (k,x) => s!"{k}={x.toBits}")
private def statsOf (s : String) : List (String × Float) := (s.splitOn ";").filterMap fun r => match r.splitOn "=" with | [k,x] => (x.toNat?).map fun n => (k,.ofBits n.toUInt64) | _ => none
private def floats (l : List Float) : String := ",".intercalate (l.map fun x => toString x.toBits)
private def floatsOf (s : String) : List Float := (s.splitOn ",").filterMap fun x => x.toNat?.map fun n => .ofBits n.toUInt64
/-- A body as a text that loses nothing: the mass, and then the parts. -/
private def bodyText (mass : Float) (l : Array Part) : String :=
  let of (v : Vec) : List Float := [v.x,v.y,v.z]
  ";".intercalate (floats [mass] :: l.toList.map fun p =>
    let f := p.frame
    let head := floats (of f.at_ ++ of f.ex ++ of f.ey ++ of f.ez ++ of p.belt ++ [p.grip,p.bounce,p.damp])
    "/".intercalate (head :: match p.shape with
      | .box s => ["box",floats (of s)] | .cylinder r h => ["cylinder",floats [r,h]] | .capsule r h => ["capsule",floats [r,h]] | .ball r => ["ball",floats [r]]
      | .hills cell rows => "hills" :: floats [cell] :: rows.toList.map fun r => floats r.toList))
private def bodyOf (s : String) : Option (Float × Array Part) := match s.splitOn ";" with
  | mass :: rows => do
    let mass ← (floatsOf mass).head?
    let parts ← rows.mapM fun r => match r.splitOn "/" with
      | head :: kind :: rest => do
        let [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,grip,bounce,damp] := floatsOf head | none
        let shape ← match kind,rest.map floatsOf with
          | "box",[[x,y,z]] => some (.box ⟨x,y,z⟩) | "cylinder",[[r,h]] => some (.cylinder r h) | "capsule",[[r,h]] => some (.capsule r h) | "ball",[[r]] => some (.ball r)
          | "hills",[cell] :: rows => some (.hills cell (rows.map (·.toArray)).toArray) | _,_ => none
        some {shape,frame := ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩,⟨j,k,l⟩⟩,belt := ⟨m,n,o⟩,grip,bounce,damp}
      | _ => none
    some (mass,parts.toArray)
  | [] => none
/-- Give a thing another body. An upright thing keeps its feet where they are. -/
private def embody (w : World) (i : Id) (t : Thing) (mass : Float) (parts : Array Part) : Array Change :=
  let rise := if t.upright then {t with parts}.stand - t.stand else 0
  #[.parts i parts,.mass i mass] ++ if rise == 0 then #[] else #[.place i {t.frame with at_ := t.at_ + (w.up t.at_).scale rise},.kick i t.velocity]
/-- Destroy a thing: a card goes into the grave, the health of everything else is empty, and a thing without health goes away. -/
def ruin (w : World) (user i : Id) : Array Change := match w.thing? i with
  | none => #[]
  | some t => (if zoneOf t != "" then lay w i "grave" else if (t.meter? "health").isSome then #[.fill i "health" (-1e15)] else #[.remove i]).push
    (.event {kind := "destroyed",who := some user,whom := some i,at_ := t.at_})
/-- Give a thing these stats in place of its own ones. -/
private def reform (t : Thing) (i : Id) (stats : List (String × Float)) (keep : List String) (form : String) (remember : Bool) : Array Change :=
  (if remember && (t.fact? "own").all (· == "") then #[.learn i "own" (statText t.stats)] else #[]) ++
  (t.stats.toArray.filterMap fun (k,_) => if keep.contains k || stats.any (·.1 == k) then none else some (.stat i k none)) ++
  (stats.toArray.filterMap fun (k,x) => if keep.contains k then none else some (.stat i k (some x))) ++ #[.learn i "form" form]

/-- The changes of a text, each with its chance. Without `Ctx.mean` the dice decide, and each chance is 1. -/
def carry (w : World) : Nat → Ctx → Float → List Act → Roll (Array (Float × Change))
  | 0,_,_,_ => pure #[]
  | fuel+1,c,p,l => do
    let mut out : Array (Float × Change) := #[]
    for a in l do
      let num (n : Num) (i : Id) : Roll Float := n.get w {c with it := i}
      match a with
      | .hit g n kind knock lift spare breaks round => for i in ← g.get w c do
        let some t := w.thing? i | continue
        let x := (← num n i)*w.stat c.user "power" 1*(if kind == "" then 1 else w.stat c.user s!"power:{kind}" 1)
        if c.user != i && !breaks && 0 < t.level "doll" then
          let x := min (t.level "doll") (max 0 x*factor w i kind)
          out := (out.push (p,.fill i "doll" (-x))).push (p,.event {kind := "blocked",who := some c.user,whom := some i,at_ := t.at_,amount := x,what := "doll"})
          continue
        let u := w.thing? c.user
        let from_ := (u.map (·.at_)).getD {}
        let up := w.up t.at_
        let push : Vec := if knock == 0 && lift == 0 then {} else ((level up (t.at_ - from_)).unitOr t.frame.ex).scale (70*knock) + up.scale (70*lift)
        let origin := if round || c.user == i || t.parts.isEmpty || u.all (·.parts.isEmpty) then none else some from_
        let h : Hit := {source := some c.this,target := i,amount := max 0 x,kind,at_ := t.at_,push,origin,breaks,spare,cause := c.name}
        out := out.push (p,.hit h)
      | .split g n kind rest =>
        let l := (← g.get w c).toList
        let l := match rest.bind (·.find? w c) with | some r => l ++ [r] | none => l
        let mut left := max 0 (← num n (l.headD c.user))
        let times := w.stat c.user "power" 1*if kind == "" then 1 else w.stat c.user s!"power:{kind}" 1
        for (i,k) in l.zipIdx do
          let some t := w.thing? i | continue
          let f := times*factor w i kind
          let x := if k + 1 == l.length || f ≤ 0 || (t.meter? "health").isNone then left else min left ((t.level "health" + t.level "shield")/f)
          left := left - x
          if 0 < x then out := out ++ (← carry w fuel {c with it := i} p [.hit .it (.lit x) kind])
      | .fill g m n => for i in ← g.get w c do
        let x ← num n i
        out := out.push (p,.fill i m (if 0 < x then x*w.stat i s!"more:{m}" 1 else x))
      | .give g m n most least => for i in ← g.get w c do
        let some t := w.thing? i | continue
        let x ← num n i
        -- The stat `bend:NAME` is a factor on each change of a state, and -1 makes a rise out of a fall.
        let x := x*w.stat i s!"bend:{m}" 1
        -- The stat `resist:NAME` is a factor on what somebody gets, and 0 is immune. With `firm:NAME` nobody else can lower it.
        let x := if 0 < x then x*w.stat i s!"resist:{m}" 1 else if c.user != i && 0 < w.stat i s!"firm:{m}" then 0 else x
        if 0 < t.level "doll" && w.hostile c.user i then continue
        if x == 0 then continue
        out := if (t.meter? m).isSome then out.push (p,.fill i m x) else out.push (p,.meter i m (some ⟨max least (min most x),most,least⟩))
        if t.tie c.this m == 0 then out := out.push (p,.tie i c.this m 1)
      | .cure g m => for i in ← g.get w c do out := out.push (p,.meter i m none)
      | .learn g k v => for i in ← g.get w c do out := out.push (p,.learn i k v)
      | .stat g s n => for i in ← g.get w c do out := out.push (p,.stat i s (some (← num n i)))
      | .limit g m least most => for i in ← g.get w c do
        let some o := (w.thing? i).bind (·.meter? m) | continue
        let a ← match least with | some n => num n i | none => pure o.least
        let b ← match most with | some n => num n i | none => pure o.most
        out := out.push (p,.meter i m (some ⟨max a (min (max a b) o.value),max a b,a⟩))
      | .cool g n skill => for i in ← g.get w c do
        let name := if skill != "" then skill else ((((w.thing? i).bind (·.fact? "used")).getD "").splitOn ";").headD ""
        if name != "" then
          let n ← num n i
          out := out.push (p,.meter i s!"cool:{name}" (some ⟨n,max n 1,0⟩))
      | .become g like keep body => if let some x := (like.find? w c).bind w.thing? then for i in ← g.get w c do
          if let some t := w.thing? i then
            out := out ++ (reform t i x.stats keep x.name true).map (p,·)
            if body && !x.parts.isEmpty && !t.parts.isEmpty then
              if (t.fact? "body").all (· == "") then out := out.push (p,.learn i "body" (bodyText t.mass t.parts))
              out := out ++ (embody w i t x.mass x.parts).map (p,·)
      | .revert g => for i in ← g.get w c do
        if let some t := w.thing? i then
          if let some old := t.fact? "own" then if old != "" then out := (out ++ (reform t i (statsOf old) [] "" false).map (p,·)).push (p,.learn i "own" "")
          if let some (mass,parts) := (t.fact? "body").bind bodyOf then out := (out ++ (embody w i t mass parts).map (p,·)).push (p,.learn i "body" "")
      | .evolve g into => for i in ← g.get w c do
        let some t := w.thing? i | continue
        out := out ++ (reform t i into.stats [] into.name false).map (p,·)
        if !t.parts.isEmpty && !into.parts.isEmpty then out := out ++ (embody w i t into.mass into.parts).map (p,·)
        for (k,m) in into.meters do
          let part := match t.meter? k with | some o => if o.least < o.most then (o.value - o.least)/(o.most - o.least) else 1 | none => 1
          out := out.push (p,.meter i k (some {m with value := if (t.meter? k).isSome then m.least + part*(m.most - m.least) else m.value}))
      | .mark g s times plus => for i in ← g.get w c do out := out.push (p,.mark {who := i,stat := s,times := ← num times i,plus := ← num plus i})
      | .deal a b g n =>
        let n := whole (← num n c.it)
        if 0 < n then out := out.push (p,.deal [⟨a.bind (·.find? w c),b.bind (·.find? w c),g,n⟩])
      | .tie g to_ axis n => if let some j := to_.find? w c then for i in ← g.get w c do out := out.push (p,.tie i j axis (← num n i))
      | .move g zone top open_ =>
        let mut k := 0
        for i in ← g.get w c do
          out := out ++ (lay w i zone k top open_).map (p,·)
          k := k+1
      | .show_ g to_ => if let some j := to_.find? w c then for i in ← g.get w c do
        if !knows w j i then out := out.push (p,.learn i "open" (match ((w.thing? i).bind (·.fact? "open")).getD "", (w.thing? i).bind (ownerOf ·) with
          | "own",some o => idText [o,j] | s,_ => idText (ids s ++ [j])))
      | .draw of n from_ into refill => if let some o := of.find? w c then
        let n := whole (← num n o)
        let deck := pile w o from_
        let more ← match refill with
          | some z => if deck.size < n then (let l := pile w o z; sample l l.size) else pure #[]
          | none => pure #[]
        for i in more, k in [0:more.size] do if n - deck.size ≤ k then out := out ++ (lay w i from_ k false).map (p,·)
        let all := deck ++ more
        let got := (all.filter (movable w · into)).extract 0 n
        for i in got, k in [0:got.size] do
          out := out ++ (lay w i into k).map (p,·)
          out := out.push (p,.event {kind := "drawn",who := some o,whom := some i})
        for _ in [all.size:n] do out := out.push (p,.event {kind := "short",who := some o,what := from_})
      | .shuffle of zone => if let some o := of.find? w c then
        let l ← sample (pile w o zone) 100000
        for i in l, k in [0:l.size] do
          out := (out.push (p,.meter i "place" (some ⟨k.real + 1,1e15,-1e15⟩))).push (p,.learn i "open" (zoneOpen zone))
      | .turnUp of n stop into away from_ => if let some o := of.find? w c then
        let mut up := #[]
        let mut done := false
        for i in (pile w o from_).extract 0 (whole (← num n o)) do
          up := up.push i
          if ← stop.get w {c with it := i} then
            done := true
            break
        for i in up, k in [0:up.size] do out := out ++ (lay w i (if done then away else into) k).map (p,·)
        if done then out := out.push (p,.event {kind := "stopped",who := some o,amount := up.size.real})
      | .spawn t by_ offset n =>
        let b := (by_.find? w c).bind w.thing?
        let f : Frame := (b.map (·.frame)).getD {}
        let own := (w.thing? c.user).bind (ownerOf ·) |>.getD c.user
        for k in [0:whole (← num n c.user)] do
          let seat := match sceneOf w c.user with | some s => if inPlay t then [(s,"seat",(w.steps.real + k.real + 1)*100)] else [] | none => []
          let side := if t.side == "" then ((w.thing? c.user).map (·.side)).getD "" else t.side
          let frame : Frame := if t.parts.isEmpty then t.frame else {t.frame with at_ := f.toWorld (offset.scale (1 + k.real))}
          out := out.push (p,.spawn {t with side,frame,ties := (own,"owner",1) :: seat ++ t.ties})
      | .copy g to_ zone => if let some o := to_.find? w c then for i in ← g.get w c do
        if let some t := w.thing? i then
          let t : Thing := {t with ties := [(o,"owner",1)],side := ((w.thing? o).map (·.side)).getD "",facts := t.facts.filter fun f => f.1 != "zone" && f.1 != "open"}
          let t := {t with facts := [("zone",zone),("open",zoneOpen zone)] ++ t.facts,meters := ("place",⟨w.steps.real*1000,1e15,-1e15⟩) :: t.meters.filter (·.1 != "place")}
          out := out.push (p,.spawn t)
      | .remove g => for i in ← g.get w c do out := out.push (p,.remove i)
      | .destroy g => for i in ← g.get w c do
        let some t := w.thing? i | continue
        if c.user != i && w.hostile c.user i && 0 < w.stat i "sturdy" then out := out.push (p,.event {kind := "kept",who := some i,whom := some c.user,at_ := t.at_,what := "sturdy"})
        else if 0 < t.level "save" then out := (out.push (p,.fill i "save" (-1))).push (p,.event {kind := "rescued",who := some i,whom := some c.user,at_ := t.at_})
        else match (t.fact? "save").filter (· != "") with
          | some s => out := out.push (p,.event {kind := "doomed",who := some c.user,whom := some i,at_ := t.at_,what := s})
          | none => out := out ++ (ruin w c.user i).map (p,·)
      | .seize g x => if let some o := x.find? w c then for i in ← g.get w c do
        let some t := w.thing? i | continue
        let o := ((w.thing? o).bind (ownerOf ·)).getD o
        out := out ++ (hand w i o).map (p,·)
        -- The first owner gets it back at the end.
        if let some old := ownerOf t then if old != o && !t.ties.any fun (_,a,x) => a == "lent" && 0 < x then out := out.push (p,.tie i old "lent" (1 - t.tie old "lent"))
      | .release g => for i in ← g.get w c do
        let some t := w.thing? i | continue
        if let some (j,a,x) := t.ties.find? fun (_,a,x) => a == "lent" && 0 < x then out := (out ++ (hand w i j).map (p,·)).push (p,.tie i j a (-x))
      | .leap g by_ offset => for i in ← g.get w c do
        if let some t := w.thing? i then
          let to_ : Vec := match by_ with
            | some x => (((x.find? w c).bind w.thing?).map fun b => b.frame.toWorld offset).getD t.at_
            | none => c.at_ + offset
          out := out.push (p,.place i {t.frame with at_ := to_})
      | .shove g v lift =>
        let from_ := ((w.thing? c.user).map (·.at_)).getD {}
        for i in ← g.get w c do
          let some t := w.thing? i | continue
          let up := w.up t.at_
          out := out.push (p,.kick i (((level up (t.at_ - from_)).unitOr t.frame.ex).scale (← num v i) + up.scale lift))
      | .order g verb target what => for i in ← g.get w c do out := out.push (p,.order {who := i,verb,target := target.bind (·.find? w c),what})
      | .use who skill at_ n card => if let some i := who.find? w c then
        let targets ← match at_ with | some g => (·.toList) <$> g.get w c | none => pure c.targets
        let n ← num n i
        out := out.push (p,.event (({skill,this := (card.find? w c).getD c.this,targets} : Deed).event i c.at_ n))
      | .queue who skill at_ n card => if let some i := who.find? w c then
        let targets ← match at_ with | some g => (·.toList) <$> g.get w c | none => pure c.targets
        let n ← num n i
        out := out.push (p,.event {({skill,this := (card.find? w c).getD c.this,targets} : Deed).event i c.at_ n with kind := "lineup"})
      | .retarget g to_ => for i in ← g.get w c do
        if let some d := ((w.thing? i).bind (·.fact? "deed")).bind Deed.read? then
          out := out.push (p,.learn i "deed" {d with targets := (← to_.get w c).toList}.text)
      | .event kind who whom n what => out := out.push (p,.event {kind,who := who.bind (·.find? w c),whom := whom.bind (·.find? w c),at_ := c.at_,amount := ← num n c.it,what})
      | .area a at_ seconds =>
        let at_ := ((at_.bind (·.find? w c)).bind w.thing?).map (·.at_) |>.getD c.at_
        out := (out.push (p,.area {a with at_ := at_ + a.at_})).push (p,.later seconds (.dry a.name))
      | .ask g =>
        let l ← g.get w c
        if !l.isEmpty then
          out := out ++ (renew w (answers l.toList)).1.map (p,·)
          for i in l do out := out.push (p,.mark {who := i,stat := "act",times := 0})
      | .deny g => for i in ← g.get w c do
        if let some t := w.thing? i then
          if (t.fact? "deed").all (· == "") then continue
          out := (out ++ (retire w i).map (p,·)).push (p,.event {kind := "denied",who := ownerOf t,whom := some c.user,what := (t.fact? "skill").getD ""})
          if let some d := Deed.read? ((t.fact? "deed").getD "") then
            if (w.thing? d.this).any (zoneOf · == "play") then out := out ++ (lay w d.this "grave").map (p,·)
      | .hurry g front => for i in ← g.get w c do out := out.push (p,.event {kind := if front then "hurry" else "delay",who := some i})
      | .again g => for i in ← g.get w c do out := out.push (p,.event {kind := "again",who := some i})
      | .mimic who of at_ => if let some i := who.find? w c then
        if let some [skill,old] := (((of.find? w c).bind w.thing?).bind (·.fact? "used")).map (·.splitOn ";") then
          let targets ← match at_ with | some g => (·.toList) <$> g.get w c | none => pure ((ids old).filter fun j => (w.thing? j).isSome)
          out := out.push (p,.event (({skill,this := i,targets} : Deed).event i c.at_ 1))
      | .roll chance good bad => do
        let x := max 0 (min 1 (← num chance c.it))
        if c.mean then
          out := out ++ (← carry w fuel c (p*x) good) ++ (← carry w fuel c (p*(1-x)) bad)
        else out := out ++ (← carry w fuel c p (if ← coin x then good else bad))
      | .if_ t a b => out := out ++ (← carry w fuel c p (if ← t.get w c then a else b))
      | .each g l => for i in ← g.get w c do out := out ++ (← carry w fuel {c with targets := [i],it := i} p l)
      | .times n l => for _ in [0:whole (← num n c.it)] do out := out ++ (← carry w fuel c p l)
      | .later s l => for (q,x) in ← carry w fuel c p l do out := out.push (q,.later (max s w.tick) x)
      | .run f => for x in f w c.user c.targets do out := out.push (p,x)
    return out

/-- The changes of a text, and the dice after it. -/
def perform (w : World) (c : Ctx) (l : List Act) (d : Dice) : Array Change × Dice := let (out,d) := (carry w 16 c 1 l).with d; (out.map (·.2),d)
/-- What a text does in the mean: each change with its chance. Show the chance to the player before the order. -/
def forecast (w : World) (c : Ctx) (l : List Act) : Array (Float × Change) := ((carry w 16 {c with mean := true} 1 l).run default).1

end Gamelib.World.Rules.Turns.Text
