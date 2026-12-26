import Gamelib.Simulation.CardDuel.Basic

/-! Write the text of each card from its data, so the words on a card always say what the engine does. Find different cards with the same words, count words and lines, and list the words that a
new player must learn. -/

namespace Gamelib.CardDuel

/-- Words of a design for its clans and its own ideas. An empty clan name makes cards of this clan look like all others. -/
structure Words where
  clans : List (Nat × String) := []
  mana : String := "mana"
  grave : String := "grave"
  vault : String := "vault"
  cover : String := "cover"
  deriving Repr, DecidableEq, Inhabited

private def join (l : List String) (sep : String) : String := sep.intercalate (l.filter (· != ""))
private def many_ (n : Nat) (one more : String) : String := if n = 1 then s!"1 {one}" else s!"{n} {more}"
private def nameOf (r : Rules) (n : Nat) : String := (r.cards[n]?).elim "?" (·.name)

def Traits.list (t : Traits) : List String :=
  (if t.guard then ["guard"] else []) ++ (if t.swift then ["swift"] else []) ++ (if t.shield then ["shield"] else []) ++ (if t.drain then ["drain"] else []) ++
  (if t.venom then ["venom"] else []) ++ if t.leap then ["leap"] else []

def Filter.text (f : Filter) (r : Rules) (w : Words) (n : Nat := 1) : String :=
  let end_ := if n = 1 then "" else "s"
  match f.only with
  | some c => nameOf r c
  | none =>
    if !f.either.isEmpty then join (f.either.map (nameOf r)) " or " else
    let clan := if f.clan = 0 then "" else (w.clans.lookup f.clan).getD ""
    let kind := match f.kind with | none => "card" | some .unit => "unit" | some .spell => "spell" | some .trap => "trap"
    join [clan,kind ++ end_,(f.most.elim "" fun k => s!"of level {k} or less"),(f.weak.elim "" fun k => s!"with attack {k} or less")] " "

private def Zone.text (z : Zone) (w : Words) : String := match z with
  | .deck => "deck" | .hand => "hand" | .field => "field" | .set => w.cover ++ "s" | .grave => w.grave | .vault => w.vault
private def Whose.text : Whose → String | .own => "your" | .foe => "an enemy" | .both => "any"

def Moment.text (m : Moment) (kind : Kind) (z : Zone) (w : Words) : String := match m with
  | .play => if kind == .spell then "" else "Played from the hand:"
  | .enter => "Arrives:" | .leave => "Falls:" | .dawn => "Start of your turn:" | .dusk => "End of your turn:"
  | .ally => "Another unit of yours arrives:" | .fall => "Another unit of yours falls:" | .cast => "You play a spell:"
  | .act => if z == .field then "Your turn:" else s!"Your turn, from the {z.text w}:"
  | .answer l => "Answer to " ++ join (l.map fun | .arrival => "an arrival" | .strike => "an attack" | .link => "an effect") " or " ++ (if z == .set || z == .field then ":" else s!", from the {z.text w}:")

def Pay.text (p : Pay) (r : Rules) (w : Words) : String := match p with
  | .mana n => s!"{n} {w.mana}" | .life n => s!"{n} life" | .self => "this card"
  | .use z n f => s!"{n} {f.text r w n} from your {z.text w}"

def Need.text (n : Need) (r : Rules) (w : Words) : String :=
  let who := match n.whose with | .own => "you have" | .foe => "the enemy has" | .both => "both have"
  let much := if n.most = 0 then "no" else if n.most < 100 then s!"{n.least} to {n.most}" else s!"{n.least} or more"
  s!"{who} {much} {(if n.zone == .field && n.filter.kind.isNone then ({n.filter with kind := some .unit} : Filter) else n.filter).text r w 2} in the {n.zone.text w}"

def Count.text (c : Count) (r : Rules) (w : Words) : String := match c with
  | .cast => "card you played this turn"
  | .units f => s!"{({f with kind := some .unit} : Filter).text r w} of yours"
  | .grave f => s!"{f.text r w} in your {w.grave}"

/-- The target in words. -/
def Aim.text (a : Aim) (r : Rules) (w : Words) : String := match a with
  | .none => "it" | .event => "it"
  | .unit s f => s!"{s.text} {({f with kind := some .unit} : Filter).text r w}"
  | .any s => (match s with | .own => "your unit or you" | .foe => "an enemy unit or the enemy" | .both => "any unit or player")
  | .card z f => s!"a {f.text r w} from your {z.text w}"
  | .cover => s!"an enemy {w.cover}"

def Effect.text (e : Effect) (aim : Aim) (r : Rules) (w : Words) : String :=
  let t := aim.text r w
  match e with
  | .hurt n => s!"{n} damage to {t}."
  | .hurtAll s n => s!"{n} damage to " ++ (match s with | .own => "your units." | .foe => "all enemy units." | .both => "all units.")
  | .burn n => s!"{n} damage to the enemy."
  | .burnBy c n => s!"{n} damage to the enemy for each {c.text r w}."
  | .heal n => s!"Heal {n}." | .bleed n => s!"Lose {n} life."
  | .draw n => s!"Draw {many_ n "card" "cards"}." | .drop n => s!"The enemy discards {many_ n "card" "cards"} by chance."
  | .destroy => s!"Destroy {t}."
  | .destroyAll s => "Destroy " ++ (match s with | .own => "your units." | .foe => "all enemy units." | .both => "all units.")
  | .bounce => s!"Return {t} to the hand."
  | .grow a h x =>
    let gain := join ([(if a = 0 then "" else s!"{if 0 < a then "+" else ""}{a} attack"),(if h = 0 then "" else s!"+{h} health")] ++ x.list) ", "
    (if aim == .none then "This gets " else s!"Give {t} ") ++ gain ++ "."
  | .growAll a h => "Your units get " ++ join [(if a = 0 then "" else s!"{if 0 < a then "+" else ""}{a} attack"),(if h = 0 then "" else s!"+{h} health")] ", " ++ "."
  | .call => s!"Put {t} on the field." | .take => s!"Take {t}." | .bury => s!"Send {t} to the {w.grave}."
  | .arrive => "Put this card on the field."
  | .make c n => s!"Make {many_ n (nameOf r c) (nameOf r c)}." | .give c n => s!"Get {many_ n (nameOf r c) (nameOf r c)} in your hand."
  | .mana n => s!"Get {n} {w.mana} this turn." | .summons n => s!"Play {many_ n "more unit" "more units"} this turn."
  | .deny => s!"{if aim == .event then "It" else t} does nothing, and a unit that used it is destroyed."

/-- One sentence group for an ability: once, moment, condition, cost and effects. -/
def Ability.text (a : Ability) (kind : Kind) (r : Rules) (w : Words) : String :=
  join ([if a.once then "Once a turn." else "",a.moment.text kind a.source w,
    if a.needs.isEmpty then "" else "If " ++ join (a.needs.map (·.text r w)) " and " ++ ":",
    if a.pays.isEmpty then "" else "Pay " ++ join (a.pays.map (·.text r w)) " and " ++ "."] ++ a.does.map (·.text a.aim r w)) " "

/-- The rules text of a card: traits, additional costs and abilities, one paragraph each. A mana cost, attack and health stand in the frame of the card and not here. -/
def Card.text (c : Card) (r : Rules) (w : Words := {}) : List String :=
  (if c.traits.list.isEmpty then [] else [join c.traits.list ", " ++ "."]) ++
  (if c.pays.isEmpty then [] else ["To play it, pay " ++ join (c.pays.map (·.text r w)) " and " ++ "."]) ++ c.abilities.map (·.text c.kind r w)

def Card.words (c : Card) (r : Rules) (w : Words := {}) : Nat := ((c.text r w).map fun s => ((s.splitOn " ").filter (· != "")).length).sum

/-- Lines in a text box with this many characters for each line. A word does not break. -/
def Card.lines (c : Card) (r : Rules) (width : Nat) (w : Words := {}) : Nat :=
  ((c.text r w).map fun s => ((s.splitOn " ").foldl (init := (1,0)) fun ((n,used) : Nat × Nat) x =>
    if used = 0 then (n,x.length) else if used+1+x.length ≤ width then (n,used+1+x.length) else (n+1,x.length)).1).sum

/-- What the engine does with a card, without its name, rarity, number of copies and place in a release. -/
def Card.meaning (c : Card) : Card := {c with name := "",rank := 0,wave := 0,copies := 0,worth := 0}

/-- Pairs of cards with equal words and an equal frame that do different things in the engine. Then one of the texts hides something. The frame shows the kind, the cost, attack, health and,
with a name for it, the clan. -/
def Rules.unclear (r : Rules) (w : Words := {}) : List (String × String) :=
  let face (c : Card) := (c.kind,c.cost,c.attack,c.health,(w.clans.lookup c.clan).getD "",c.vault,c.plain,c.text r w)
  let l := (r.cards.toList.map fun c => (c,face c)).zipIdx
  l.flatMap fun ((a,x),i) => l.filterMap fun ((b,y),j) => if i < j && x == y && a.meaning != b.meaning then some (a.name,b.name) else none

/-- Ideas that a player must know to read a card. -/
inductive Idea where
  | trait (name : String)
  | moment (name : String)
  | effect (name : String)
  | cost | condition | cover | vault | grave
  deriving Repr, DecidableEq, Inhabited

def Effect.idea : Effect → String
  | .hurt _ | .hurtAll .. | .burn _ | .burnBy .. => "damage" | .heal _ | .bleed _ => "life" | .draw _ => "draw" | .drop _ => "discard" | .destroy | .destroyAll _ => "destroy" | .bounce => "return"
  | .grow .. | .growAll .. => "grow" | .call | .arrive => "bring" | .take | .bury => "search" | .make .. | .give .. => "make" | .mana _ => "more mana" | .summons _ => "more units" | .deny => "deny"

def Moment.idea : Moment → Option String
  | .play => none | .enter => some "arrives" | .leave => some "falls" | .dawn | .dusk => some "turn" | .ally | .fall | .cast => some "watch" | .act => some "use" | .answer _ => some "answer"

def Ability.ideas (a : Ability) : List Idea :=
  (a.moment.idea.toList.map Idea.moment) ++ (if a.needs.isEmpty then [] else [Idea.condition]) ++ (if a.pays.isEmpty then [] else [Idea.cost]) ++
  (if a.source == .set then [Idea.cover] else if a.source == .grave || (a.aim matches .card .grave _) then [Idea.grave] else []) ++ a.does.map fun e => Idea.effect e.idea

def Card.ideas (c : Card) : List Idea :=
  (c.traits.list.map Idea.trait ++ (if c.vault then [Idea.vault] else []) ++ (if c.pays.isEmpty then [] else [Idea.cost]) ++ c.abilities.flatMap Ability.ideas).eraseDups

/-- New ideas in each lesson, if a lesson shows these cards after the lessons before it. -/
def newIdeas (r : Rules) (lessons : List (List Nat)) : List (List Idea) :=
  (lessons.foldl (init := (([] : List Idea),([] : List (List Idea)))) fun (known,out) l =>
    let now := (l.flatMap fun c => (r.cards[c]?).elim [] (·.ideas)).eraseDups.filter (!known.contains ·)
    (known ++ now,now :: out)).2.reverse

end Gamelib.CardDuel
