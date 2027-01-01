import Gamelib.Tactic.Brief.Topic
import Gamelib.Tactic.Brief.Whole
import Gamelib.Tactic.Brief.World.Words
import Gamelib.World.Check.Pace
import Gamelib.World.Check.Reach

/-! One list of topics for every game in one world. A topic belongs to a game because the game uses some words: a vehicle has the stat `seats`, and water is an area of the kind `water`. So a game that
mixes ships, trade and fights gets the topics of all three, and nobody chooses a list. The topics themselves stand in `Tactic.Brief.World.Topics`.

Some parts of a game are not in the world, for example a screen or a network. `Shown` asks for each of them, and a missing part needs a reason. -/

namespace Gamelib.DesignDoc
open Lean Gamelib.World.Check

/-- Whether a game has a part. If not, say why. -/
inductive Brief.Has where
  | yes
  | no (why : String)
  deriving Repr, DecidableEq, Inhabited

/-- Parts of a game that the world does not hold. No field has a standard value, so nobody forgets one. -/
structure Brief.Shown where
  /-- Somebody plays at a screen with an input device. -/
  screen : Has
  sound : Has
  /-- The game has people or creatures with moving pictures or models. -/
  figures : Has
  /-- People play over a network. -/
  network : Has
  /-- The game also exists as cards, boards or pieces on a table. -/
  table : Has
  /-- A headset or the whole body controls the game. -/
  headset : Has
  /-- The game tells a story with people who speak. -/
  story : Has
  /-- A language model speaks with the player. -/
  freeTalk : Has
  /-- The player acts in time with music. -/
  music : Has
  /-- Something stays from one session to the next one, apart from a save, such as levels, ranks or a collection. -/
  growth : Has
  /-- Players pay with real money. -/
  money : Has
  /-- The game has several levels, missions, maps or opponents one after another. -/
  levels : Has
  /-- Several people play the same game at once, at one screen, one table or over a network. -/
  together : Has
  /-- There is something to collect, such as cards, creatures, heroes, cars or recipes. -/
  collection : Has
  deriving Repr, Inhabited

namespace Brief.Shown
/-- The parts with their names. -/
def parts (s : Shown) : List (String × Has) := [("screen",s.screen),("sound",s.sound),("figures",s.figures),("network",s.network),("table",s.table),("headset",s.headset),("story",s.story),
  ("freeTalk",s.freeTalk),("music",s.music),("growth",s.growth),("money",s.money),("levels",s.levels),
  ("together",s.together),("collection",s.collection)]
end Brief.Shown

/-- All that the topics read: what the runs showed and the other parts of the game. -/
structure Brief.Contents where
  seen : Seen
  shown : Shown
  /-- Orders that a person can give, also if no computer player gives them. -/
  verbs : List String := []
  deriving Inhabited

namespace Brief.Contents
variable (c : Contents)
/-- The words that the game itself puts into the world: those of the things and areas of the start and all orders. Marks and other words of a rule at work do not count. -/
def own : List Word := ((c.seen.first.things.toList.flatMap wordsOf) ++ c.seen.first.areas.toList.map (fun a => Word.mk .area a.kind) ++ (c.seen.of .verb ++ c.verbs).map (Word.mk .verb) ++
  (c.seen.things.drop c.seen.first.things.size).flatMap wordsOf).eraseDups
/-- All words in use. -/
def words : List Word := (c.own ++ c.seen.words.map (·.1)).eraseDups
/-- The words that fit a pattern such as `stat seats`, `stat dig:*` or `verb *`. -/
def find (_ : Contents) (patterns : List String) (l : List Word) : List Word := l.filter fun w => patterns.any fun p => Words.fits p (toString w)
def has (part : String) : Bool := c.shown.parts.any fun (n,h) => n == part && h == .yes
end Brief.Contents

/-- A topic that follows from the contents of a game.

* `on` lists patterns of words, such as `stat seats` or `area water`. The topic belongs to each game that uses one of them. A row of the topic must link a definition of the design that
holds one of these words, and one of its samples must read such a definition. For an event the texts of the event count, such as the names of the attacks.
* `part` names a part of `Shown` in place of a word. `if_` is any other condition. Without all three, the topic belongs to every game.
* `each` asks for every word of the game that fits, and not for one of them.
* `types` are types of the tools that give the answer, for example a search for dead ends. A row must link a definition with such a value.
* `typed` lists types that count only if the game has the given part. So a game at a screen shows its table of keys, and a game on a table does not need one.
* `asks` are the questions that the rows must answer. It stands in the message for a missing topic. -/
structure Brief.Ask where
  title : String
  asks : String
  on : List String := []
  part : Option String := none
  if_ : Option (Contents → Bool) := none
  each : Bool := false
  types : List Name := []
  typed : List (String × List Name) := []
  deriving Inhabited

namespace Brief.Ask
/-- Every game needs this topic. Nobody can waive it. -/
def always (a : Ask) : Bool := a.on.isEmpty && a.part.isNone && a.if_.isNone

/-- The types that the topic demands in this game. -/
def wants (a : Ask) (c : Contents) : List Name := a.types ++ (a.typed.filter fun t => c.has t.1).flatMap (·.2)

/-- Why the topic belongs to the game, or nothing. -/
def reason? (a : Ask) (c : Contents) : Option String :=
  if a.always then some "every game needs it" else
  match c.find a.on c.words with
  | w :: _ => some s!"the game uses the {w}"
  | [] => match a.part.filter c.has with
    | some p => some s!"the game has the part '{p}'"
    | none => if a.if_.any fun f => f c then some "the contents of the game ask for it" else none

/-- The topics of a game. Words of the game that no topic names come under the topic of their table, see `rest`. -/
def choose (all : List Ask) (c : Contents) : List (Ask × String) := all.filterMap fun a => (a.reason? c).map (a,·)

/-- For each table, the words of the game that no topic names. They get a topic of their own, so a new word can never stay without a question. -/
def rest (all : List Ask) (c : Contents) : List Ask :=
  let named := all.flatMap (·.on)
  let left := c.own.filter fun w => !named.any fun p => Words.fits p (toString w)
  let of (t : Table) (title asks : String) : List Ask := match left.filter (·.table == t) with
    | [] => []
    | l => [{title,asks,on := l.map toString,each := true}]
  of .verb "Other orders" "What does each of these orders do, who can give it, and when is it impossible?" ++
  of .stat "Other numbers of the things" "What does each of these numbers change, in which unit, and who has more or less of it?" ++
  of .meter "Other meters" "What fills and empties each of these meters, how fast, and what happens at its ends?" ++
  of .good "Goods" "Where does each good come from, what is it good for, what is it worth, and how does it leave the game?" ++
  of .fact "Other facts" "Who learns each of these facts, how, and what does it change?" ++
  of .tie "Other ties" "What does each tie mean, how does it grow and fall, and what follows from it?" ++
  of .area "Other areas" "What does each kind of area do to those who are in it?"
end Brief.Ask

/-- All texts in the definitions of the design that these definitions use. -/
def Brief.textsOf (env : Environment) (names : List Name) : List String := Id.run do
  let mut seen : NameSet := {}
  let mut todo := names
  let mut out : Std.HashSet String := {}
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    if Brief.Probe.owned env c then
      if let some v := (env.find? c).bind (·.value? (allowOpaque := true)) then
        todo := v.getUsedConstants.toList ++ todo
        out := literals v out
  return out.toList
where
  literals (e : Expr) (out : Std.HashSet String) : Std.HashSet String := match e with
    | .lit (.strVal s) => out.insert s
    | .app f a => literals a (literals f out)
    | .lam _ _ b _ | .mdata _ b | .proj _ _ b => literals b out
    | .letE _ _ v b _ => literals b (literals v out)
    | _ => out

/-- The problems of one topic with its rows: no row, no sample, or no definition with the words of the topic. `texts` gives the texts behind the links of a row, and `read` those behind its samples. -/
def Brief.Ask.issues {K : Type} [BEq K] [ToString K] (a : Ask) (reason : String) (c : Contents) (rows : List (Brief K)) (keys : List K) (texts read : Brief K → List String) : List String :=
  let mine := rows.filter fun r => keys.contains r.key
  if mine.isEmpty then [s!"topic '{a.title}' has no row, but {reason}. {a.asks}"] else
  -- The name of an event stands in the library. The text of the event, such as the name of an attack, stands in the design.
  let told := (a.on.filter (·.startsWith "event ")).flatMap fun p => (c.seen.what (p.drop 6).toString).filterMap fun (x,_) => if x == "" then none else some x
  let inUse := if a.each then (c.find a.on c.own).map (·.name) else ((c.find a.on (c.words.filter fun w => w.table != .event)).map (·.name) ++ told).eraseDups
  if inUse.isEmpty then [] else
  let holds (l : List String) (w : String) : Bool := l.any fun t => t == w || (t != "" && t.endsWith ":" && w.startsWith t)
  let linked := mine.flatMap texts
  let sampled := mine.flatMap read
  if a.each then
    (inUse.filter (!holds linked ·)).map (fun w => s!"topic '{a.title}' says nothing about '{w}'. Link a definition that holds it") ++
    if inUse.any (holds sampled) then [] else [s!"no sample of topic '{a.title}' reads a definition with one of its words: {", ".intercalate (inUse.take 8)}"]
  else
    (if inUse.any (holds linked) then [] else [s!"topic '{a.title}' links no definition of the design with one of its words: {", ".intercalate (inUse.take 8)}"]) ++
    if inUse.any (holds sampled) then [] else [s!"no sample of topic '{a.title}' reads a definition with one of its words: {", ".intercalate (inUse.take 8)}"]

end Gamelib.DesignDoc
