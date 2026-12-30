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
  exile : String := "exile"
  /-- The names of the keys of facts and marks, such as "level". -/
  keys : List (Nat × String) := []
  /-- The names of single facts, such as "fire" for the number 2 of the element. -/
  facts : List ((Nat × Int) × String) := []
  /-- The names of the kinds of recipes by their key, such as "Fusion" for the number 1. -/
  recipes : List (Nat × String) := []
  deriving Repr, DecidableEq, Inhabited

private def join (l : List String) (sep : String) : String := sep.intercalate (l.filter (· != ""))
private def many_ (n : Nat) (one more : String) : String := if n = 1 then s!"1 {one}" else s!"{n} {more}"

def Traits.list (t : Traits) : List String :=
  (if t.guard then ["guard"] else []) ++ (if t.swift then ["swift"] else []) ++ (if t.shield then ["shield"] else []) ++ (if t.drain then ["drain"] else []) ++
  (if t.venom then ["venom"] else []) ++ (if t.leap then ["leap"] else []) ++ (if t.pierce then ["pierce"] else []) ++ (if t.double then ["double strike"] else []) ++ (if t.firm then ["firm"] else []) ++
  (if t.safe then ["safe"] else []) ++ (if t.veiled then ["veiled"] else []) ++ (if t.still then ["still"] else []) ++ (if t.mute then ["mute"] else []) ++ (if t.whole then ["whole"] else []) ++ (if t.immune then ["immune"] else []) ++ (if t.calm then ["calm"] else []) ++
  (if t.wide then ["strikes all"] else []) ++ (if t.silent then ["silent"] else []) ++ (if t.lost then ["lost"] else []) ++ (if t.eager then ["eager"] else []) ++ (if t.shy then ["shy"] else []) ++ (if t.light then ["light"] else []) ++ (if t.rush then ["rush"] else []) ++ (if t.gear then ["weapon"] else []) ++ (if t.lurk then ["lurking"] else []) ++ (if t.elusive then ["elusive"] else []) ++ (if t.stout then ["stout"] else []) ++ (if t.mirror then ["mirror"] else []) ++ (if t.loyal then ["loyal"] else []) ++ (if t.precious then ["precious"] else []) ++ (if t.rooted then ["rooted"] else []) ++
  (if t.keen then ["first strike"] else []) ++ (if t.high then ["high"] else []) ++ (if t.tall then ["tall"] else []) ++ (if t.dread then ["dread"] else []) ++ (if t.watchful then ["watchful"] else []) ++ (if t.meek then ["meek"] else []) ++ if t.post then ["post"] else []

/-- Colors with their numbers, such as "2 fire + 1 of any color". `Words.facts` names a color as the number of the fact `Rules.typed`. -/
def huesText (r : Rules) (w : Words) (l : List (Nat × Nat)) : String :=
  join (l.map fun (c,n) => s!"{n} " ++ if c = 0 then "of any color" else (w.facts.lookup (r.typed,(c : Int))).getD s!"of color {c}") " + "
/-- One of these colors. -/
def yieldText (r : Rules) (w : Words) (l : List Nat) : String := join (l.eraseDups.map fun (c : Nat) => (w.facts.lookup (r.typed,(c : Int))).getD s!"color {c}") " or "
def Ail.text : Ail → String | .poison => "poisoned" | .burn => "burned" | .sleep => "asleep" | .numb => "numb" | .daze => "dazed"

/-- One fact in words: its own name if it has one, or the key with its limits. -/
def Range.text (g : Range) (w : Words) : String :=
  let key := (w.keys.lookup g.key).getD "fact"
  match if g.least = g.most then w.facts.lookup (g.key,g.least) else none with
  | some n => n
  | none => if g.least = g.most then s!"{key} {g.least}" else if g.most = 1000000 then s!"{key} {g.least} or more" else if g.least = 0 then s!"{key} {g.most} or less" else s!"{key} {g.least} to {g.most}"

private def Pose.text : Pose → String | .attack => "attack" | .defense => "defense" | .hidden => "hidden defense"

def Filter.text (f : Filter) (r : Rules) (w : Words) (n : Nat := 1) : String :=
  let end_ := if n = 1 then "" else "s"
  match f.only with
  | some c => r.nameOf c
  | none =>
    if !f.either.isEmpty then join (f.either.map r.nameOf) " or " else
    let clan := if f.clan = 0 then "" else (w.clans.lookup f.clan).getD ""
    let kind := if f.gear then "weapon" else match f.kind with | none => "card" | some .unit => "unit" | some .spell => "spell" | some .trap => "trap"
    let (named,ranged) := f.facts.partition fun g => g.least = g.most && (w.facts.lookup (g.key,g.least)).isSome
    let built := match f.built with | none => "" | some true => "built" | some false => "plain"
    join [built,join (named.map (·.text w)) " ",clan,kind ++ end_,(if ranged.isEmpty then "" else "with " ++ join (ranged.map (·.text w)) " and "),(f.pose.elim "" fun p => s!"in {p.text}"),(if f.up then "face up" else ""),(f.wounded.elim "" fun x => if x then "with lost health" else "with full health"),(f.words.elim "" fun t => s!"with {join t.list " and "}"),
      (f.strong.elim "" fun k => s!"with attack {k} or more"),(f.most.elim "" fun k => s!"of level {k} or less"),(f.weak.elim "" fun k => s!"with attack {k} or less"),
      if f.lacks.isEmpty then "" else "without " ++ join (f.lacks.map (·.text w)) " or "] " "

private def Zone.text (z : Zone) (w : Words) : String := match z with
  | .deck => "deck" | .hand => "hand" | .field => "field" | .set => w.cover ++ "s" | .grave => w.grave | .vault => w.vault | .stand => "face-up support" | .exile => w.exile
/-- At a table of more than two, words for all opponents and for all players. -/
private def crowd (r : Rules) (s : String) : String :=
  if r.players ≤ 2 then s else
  [("The life of the enemy is","The life of each enemy is"),("the enemy has","the enemies have"),("life that the enemy","life that the enemies"),("of the enemy","of the enemies"),("the enemy","each enemy"),("The enemy","Each enemy"),
    ("both players","all players"),("Both players","All players"),("both have","all have")].foldl (fun s (a,b) => s.replace a b) s
/-- The words for the players of a text. The opponent whom a player faces gets the words of a table of two. -/
private def Whose.say (x : Whose) (r : Rules) (own foe both : String) : String := match x with | .own => own | .rival => foe | .foe => crowd r foe | .both => crowd r both
private def Whose.text (r : Rules) : Whose → String | .own => "your" | .foe => "an enemy" | .rival => if r.players ≤ 2 then "an enemy" else "the enemy's" | .both => "any"

def Happening.text (h : Happening) (what whose : String) (w : Words) : String := match h with
  | .arrives => s!"{what} arrives" | .built => s!"{what} arrives by a recipe" | .brought => s!"{what} arrives by an effect or a recipe" | .leaves => s!"{what} leaves the field" | .buried => s!"{what} goes to {whose} {w.grave}" | .exiled => s!"{what} goes to {whose} {w.exile}"
  | .found => s!"an effect takes {what} into {whose} hand" | .flips => s!"{what} turns face up" | .attacks => s!"{what} attacks" | .slays => s!"{what} defeats a unit in a fight" | .slain => s!"{what} falls in a fight"
  | .scores => s!"{what} damages a player in a fight" | .casts => s!"{what} is played" | .acts => s!"an ability of {what} is used" | .dawn => "a turn starts" | .dusk => "a turn ends"
  | .battle => "a battle starts" | .truce => "a battle ends" | .fought => s!"{what} was in a fight" | .broken => s!"an effect destroys {what}"
  | .discarded => s!"{what} goes from {whose} hand to the {w.grave}" | .milled => s!"{what} goes from {whose} deck to the {w.grave}" | .burned => s!"an effect takes life from {if whose == "your" then "you" else "a player"}"
  | .drawn => s!"{what} is drawn" | .offered => s!"{what} pays a cost" | .melted => s!"{what} is a part of a recipe" | .sent => s!"an effect sends {what} to {whose} {w.grave}" | .ousted => s!"{what} leaves the field by an effect of the enemy"
  | .hurt => s!"{what} takes damage" | .mended => s!"{if whose == "your" && what == "a card of yours" then "a unit of yours or you" else what} gets health back" | .stored => s!"{what} goes to {whose} {Zone.vault.text w}"
  | .turns => s!"the pose of {what} changes" | .laid => s!"{what} is put face down" | .returned => s!"{what} returns from the table to a hand or a deck" | .moved => s!"{what} moves to another place"
  | .sown => s!"{what} that gives {w.mana} comes to the table" | .blocks => s!"{what} blocks"
  | .rule _ => "the special event of this game happens"

private def Touch.text (w : Words) : Touch → String
  | .deck => "moves a card from a deck" | .bring => "brings a unit" | .grave => s!"moves a card from a {w.grave}" | .destroy => "destroys a card" | .exile => s!"sends a card into {w.exile}" | .deny => "cancels something"

private def Beat.text : Beat → String
  | .opening => "at its start" | .before => "before the count" | .count => "at the count" | .after => "after the damage" | .closing => "at its end"
private def Span.text : Span → String | .fight => "until the fight ends" | .turn => "this turn" | .next => "until the end of the next turn" | .stay => "for the rest of the duel" | .round => "until your next turn" | .ends n => s!"until {n+1} turns have ended"

def Moment.text (m : Moment) (kind : Kind) (z : Zone) (w : Words) (r : Rules := {cards := #[]}) : String := match m with
  | .play => if kind == .spell then "" else "Played from the hand:"
  | .enter => "Arrives:" | .leave => "Falls:" | .dawn => "Start of your turn:" | .dusk => "End of your turn:"
  | .ally => "Another unit of yours arrives:" | .fall => "Another unit of yours falls:" | .cast => "You play a spell:"
  | .act => if z == .field then "Your turn:" else s!"Your turn, from the {z.text w}:"
  | .answer l =>
    let name (e : Event) : String := match e with
      | .arrival => "an arrival"
      | .strike => "an attack" | .link => "an effect" | .linkOf k => (match k with | .unit => "an effect of a unit" | .spell => "a spell" | .trap => "a trap") | .attempt => "a unit that is about to arrive" | .building => "a unit that is about to arrive by a recipe" | .any => "anything"
      | .linkAt f => s!"an effect that aims at your {({f with kind := some .unit} : Filter).text r w}" | .fight => "a fight"
      | .linkDoes x => "an effect that " ++ join (x.map (Touch.text w)) " or " | .linkFrom z => s!"an effect from the {z.text w}"
    "Answer to " ++ join (l.map name) " or " ++ (if z == .set || z == .field then ":" else s!", from the {z.text w}:")

  | .follow => ""
  | .brink => "If damage would take your last life, you keep the life from before:"
  | .instead self f => s!"If {if self then "this card" else s!"a {({f with kind := some .unit} : Filter).text r w} of yours"} would be destroyed, you can save it" ++ (if self && z != .grave then ":" else s!" from the {z.text w}:")
  | .when h self whose f =>
    let what := if self then "this card" else whose.say r (s!"a {f.text r w} of yours") (s!"an enemy {f.text r w}") (s!"a {f.text r w}")
    let turn := whose.say r "your turn" "a turn of the enemy" "a turn"
    let named (k : Nat) : String := (r.customs[k]?).elim "?" fun x => if x.words.endsWith "." then (x.words.dropEnd 1).toString else x.words
    let text := match h with | .dawn => s!"{turn} starts" | .dusk => s!"{turn} ends" | .battle => s!"the battle of {turn} starts" | .truce => s!"the battle of {turn} ends" | .rule k => s!"this happens to {what} ({named k})" | h => h.text what (if self || whose == .own then "your" else "the") w
    "When " ++ text ++ (if z == .field || z == .stand || z == .set || self then ":" else s!", from the {z.text w}:")

def Pay.text (p : Pay) (r : Rules) (w : Words) : String := match p with
  | .mana n => s!"{n} {w.mana}" | .life n => s!"{n} life" | .self => "this card"
  | .use z n f => s!"{n} {f.text r w n} from your {z.text w}"
  | .banish z n f => s!"{n} {f.text r w n} from your {z.text w} into {w.exile}" | .detach n => s!"{many_ n "card" "cards"} below this" | .unmark k n => s!"{n} {(w.keys.lookup k).getD "mark"}" | .half => "half of your life"
  | .top n lost => if lost then s!"{many_ n "card" "cards"} from the top of your deck, out of the game face down" else s!"{many_ n "card" "cards"} from the top of your deck" | .show n f => s!"show {n} {f.text r w n} of your hand"
  | .deck z n f => s!"{n} {f.text r w n} from your {z.text w} into the deck" | .summon => "a normal summon" | .total z k a b f => s!"{f.text r w 2} from your {z.text w} with {(w.keys.lookup k).getD "fact"} {if a = b then s!"{a}" else s!"{a} to {b}"} in all" | .many z a b f => s!"{a} to {b} {f.text r w b} from your {z.text w}" | .vanish z n f => s!"{n} {f.text r w n} from your {z.text w}, out of the game face down" | .force n => s!"{n} attack of this" | .spend k n => s!"{n} {(w.keys.lookup k).getD "mark"} of yours" | .rule k => (r.customs[k]?).elim "?" (·.words)
  | .lot z a b k chance => (if a = b then s!"{a}" else s!"{a} to {b}" ++ if k ≤ 1 then "" else s!" (in steps of {k})") ++ s!" cards{if chance then " by chance" else ""} from your {z.text w}, out of the game face down"
  | .tap => "this card rests" | .tint n l => s!"{n} {w.mana}{if l.isEmpty then "" else s!" ({huesText r w l})"}" | .surge a b => s!"{a} to {b} {w.mana}" | .wound n => s!"{n} health of this"
  | .unload n l => s!"{many_ n "card" "cards"} that give color, from below this{if l.isEmpty then "" else s!" ({huesText r w l})"}"
  | .prey n f => s!"{n} {({f with kind := some .unit} : Filter).text r w n} of the enemy"

private def Need.cards (n : Need) (r : Rules) (w : Words) : String :=
  let who := n.whose.say r "you have" "the enemy has" "both have"
  let much := if n.most = 0 then "no" else if n.most < 100 then s!"{n.least} to {n.most}" else s!"{n.least} or more"
  s!"{who} {much} {(if n.zone == .field && n.filter.kind.isNone then ({n.filter with kind := some .unit} : Filter) else n.filter).text r w 2} in the {n.zone.text w}"

def Need.text (n : Need) (r : Rules) (w : Words) : String :=
  let who := n.whose.say r "you have" "the enemy has" "both have"
  let count : Need := {n with filter := if n.zone == Zone.field && n.filter.kind.isNone then {n.filter with kind := some Kind.unit} else n.filter}
  join [if n.under || (n.least = 0 && 100 ≤ n.most) then "" else n.cards r w,
    if n.fewer then s!"{who} fewer {count.filter.text r w 2} in the {n.zone.text w} than the other player" else "",if n.behind then s!"{who} less life than the other player" else "",
    if n.chain = 0 then "" else s!"{many_ n.chain "effect" "effects"} or more wait on the chain",n.brought.elim "" fun f => s!"{who} brought only a {f.text r w} by effects or recipes this turn",
    if n.single then s!"all cards in {n.whose.say r "your" "the enemy" "each"} {n.zone.text w} are different" else "",if n.fell then "a unit fell" else "",if n.under then s!"{if n.most = 0 then "no" else if n.most < 100 then s!"{n.least} to {n.most}" else s!"{n.least} or more"} {n.filter.text r w 2} below this" else "",n.rule.elim "" fun k => (r.customs[k]?).elim "?" (·.words),n.direct.elim "" fun x => if x then "the attack goes to a player" else "the attack goes to a unit",
    if n.early then "it is the start of your main phase" else "",if n.cast = 0 then "" else s!"you played {many_ n.cast "card" "cards"} or more this turn before",if n.arrivals = 0 then "" else s!"{who} {many_ n.arrivals "arrival" "arrivals"} or more this turn",n.life.elim "" fun k => s!"{who} {k} life or less",n.mine.elim "" fun x => if x then "it is your turn" else "it is the turn of the enemy",
    if n.turns = 0 then "" else s!"it is your turn {n.turns} or later",n.front.elim "" fun x => if x then "this stands in front" else "this does not stand in front",
    n.stage.elim "" fun | .main => "it is before the battle" | .battle => "it is the battle" | .last => "it is after the battle" | .start => "it is the start of the turn" | .finish => "it is the end of the turn"] " and "

def Count.text (c : Count) (r : Rules) (w : Words) : String := match c with
  | .cast => "card you played this turn"
  | .units f => s!"{({f with kind := some .unit} : Filter).text r w} of yours"
  | .grave f => s!"{f.text r w} in your {w.grave}"
  | .zone s z f => s!"{f.text r w} in " ++ (s.say r "your " "the enemy " "each ") ++ z.text w
  | .marks k => s!"{(w.keys.lookup k).getD "mark"} on this"
  | .force => "point of its attack" | .wall => "point of its defense" | .fact k => s!"{(w.keys.lookup k).getD "fact"} of it" | .life s => s.say r "life of yours" "life of the enemy" "life of both players"
  | .fuel => s!"{w.mana} from cards below" | .prizes s => s!"prize that {s.say r "you" "the enemy" "both players"} must still take" | .taken s => s!"prize that {s.say r "you" "the enemy" "both players"} took"
  | .below => "card below this" | .kept => "of them" | .keptForce => "point of their attack" | .chain => "effect on the chain" | .just n => s!"{n}" | .short z => s!"card that the enemy has more than you in the {z.text w}" | .paid => "card that you paid" | .bundles n => s!"{n} cards that you paid"
  | .parts f => s!"{f.text r w} among the parts of this"
  | .health => "point of its health" | .missing s => (s.say r "life that you" "life that the enemy" "life that the players") ++ (if s == .foe then " has lost" else " have lost")
  | .armor s => (s.say r "armor of yours" "armor of the enemy" "armor of both players") | .event => "point of it"
  | .purse s k => (w.keys.lookup k).getD "mark" ++ (s.say r " of yours" " of the enemy" " of both players") | .rule k => (r.customs[k]?).elim "?" (·.words)

/-- The target in words. -/
def Aim.text (a : Aim) (r : Rules) (w : Words) : String :=
  let all (z : Zone) (f : Filter) (s : Whose) (o : Bool) : String := (s.say r "all your " "all enemy " "all ") ++ (if o then "other " else "") ++ (if z == .field then ({f with kind := some .unit} : Filter) else f).text r w 2 ++ (if z == .field then "" else s!" in the {z.text w}")
  match a with
  | .none => "it" | .event => "it"
  | .unit s f => s!"{s.text r} {({f with kind := some .unit} : Filter).text r w}"
  | .any s => (s.say r "your unit or you" "an enemy unit or the enemy" "any unit or player")
  | .card z f s => s!"a {f.text r w} from " ++ (s.say r "your " "the enemy " "any ") ++ z.text w
  | .thing s => s!"{s.text r} card on the table"
  | .cover => s!"an enemy {w.cover}"
  | .fighter s => (s.say r "your" "the enemy" "a") ++ " unit in this fight"
  | .top n f s => s!"a {f.text r w} from the {n} known cards on top of " ++ (s.say r "your deck" "the enemy deck" "a deck")
  | .front s => s!"{s.text r} front unit" | .bench s f => s!"{s.text r} {({f with kind := some .unit} : Filter).text r w} behind the front"
  | .every z f s o => all z f s o
  | .rest z f s => all z f s false ++ " except them"
  | .pair x y => s!"{x.text r w} and {y.text r w}" | .named f => if f == {} then "a card that you name" else s!"a {f.text r w} that you name" | .lane s => s!"{s.text r} card in the column of this"
  | .support s f => s!"{s.text r} {f.text r w} among the spells and traps on the table" | .origin => "the card of this effect" | .offered => "one of them" | .this => "this card" | .newest => "your newest unit" | .tops n => s!"all of the {n} known cards on top of your deck" | .modes l => s!"one of {l.length}"
  | .kept z => if z == .field then "them" else if z == .exile then s!"them from {w.exile}" else s!"them from the {z.text w}"

private def signed (n : Int) (what : String) : String := if n = 0 then "" else s!"{if 0 < n then "+" else ""}{n} {what}"

/-- A ban in one sentence about `who`. -/
def Ban.text (b : Ban) (who : String) (w : Words) (r : Rules := {cards := #[]}) : String :=
  let no (what : String) := s!"{who} cannot {what}."
  match b with
  | .arrive => no "bring units by effects or recipes" | .act z => no s!"use abilities from the {z.text w}" | .play k => no (match k with | .unit => "play units" | .spell => "play spells" | .trap => "play traps")
  | .strike => no "attack" | .draw => no "draw by effects" | .grave => s!"{who}: cards go into {w.exile} in place of the {w.grave}."
  | .bring f => s!"{who} can bring only a {f.text r w} by effects or recipes." | .answer => no "answer"
  | .search => no "take cards from the deck" | .turnDraw => no "draw at the start of the turn" | .card n => no s!"use {r.nameOf n}" | .fights => no "lose life in fights" | .burns => no "lose life by effects"
  | .column _ => s!"{who}: spells and traps in one column do nothing."
  | .touch t => s!"{who}: no effect {t.text w}." | .hollow k => s!"{who}: other {match k with | .unit => "units" | .spell => "spells" | .trap => "traps"} do nothing." | .hollowCard n => s!"{who}: {r.nameOf n} does nothing."
  | .differ k => s!"{who} can have only one unit of each {(w.keys.lookup k).getD "fact"}." | .agree k => s!"{who} can have only units of one {(w.keys.lookup k).getD "fact"}."
  | .half => s!"{who} take half of all damage."
  | .retreat => no "retreat"
  | .slow => no "use a spell before the turn after it was set" | .losing f => s!"{who}: each {f.text r w} goes into {w.exile} in place of the {w.grave}."
  | .set k => no (match k with | .unit => "lay units face down" | .spell => "lay spells face down" | .trap => "lay traps face down")
  | .rule k => s!"{who}: {(r.customs[k]?).elim "?" (·.words)}"
  | .fewer u n => s!"{who}: {many_ n "place" "places"} less for {if u then "units" else "spells and traps"}."
  | .more k => no s!"bring more than {many_ k "unit" "units"} by effects and recipes in a turn"

private def Whose.units : Whose → String | .own => "your units" | .foe => "all enemy units" | .rival => "all units of the enemy" | .both => "all units"
private def Whose.people (x : Whose) (r : Rules) : String := x.say r "You" "The enemy" "Both players"

def Effect.text (e : Effect) (aim : Aim) (r : Rules) (w : Words) (picks : Nat × Nat := (1,1)) : String :=
  let t := (if picks == (1,1) || aim == .none then "" else if picks.1 = picks.2 then s!"{picks.1} of: " else s!"{picks.1} to {picks.2} of: ") ++ aim.text r w
  match e with
  | .hurt n => s!"{n} damage to {t}."
  | .hurtAll s n => s!"{n} damage to " ++ (s.say r "your units." "all enemy units." "all units.")
  | .burn n => s!"{n} damage to the enemy."
  | .burnBy c n => s!"{n} damage to the enemy for each {c.text r w}."
  | .heal n => s!"Heal {n}." | .bleed n => s!"Lose {n} life."
  | .draw n => s!"Draw {many_ n "card" "cards"}." | .drop n => s!"The enemy discards {many_ n "card" "cards"} by chance."
  | .destroy => s!"Destroy {t}."
  | .destroyAll s => "Destroy " ++ (s.say r "your units." "all enemy units." "all units.")
  | .bounce => s!"Return {t} to the hand."
  | .grow a h x =>
    let gain := join ([(if a = 0 then "" else s!"{if 0 < a then "+" else ""}{a} attack"),(if h = 0 then "" else s!"+{h} health")] ++ x.list) ", "
    (if aim == .none then "This gets " else s!"Give {t} ") ++ gain ++ "."
  | .growAll a h => "Your units get " ++ join [(if a = 0 then "" else s!"{if 0 < a then "+" else ""}{a} attack"),(if h = 0 then "" else s!"+{h} health")] ", " ++ "."
  | .call => s!"Put {t} on the field." | .restore => s!"Return {t} to the field of the owner." | .take => s!"Take {t}." | .bury => s!"Send {t} to the {w.grave}."
  | .arrive => "Put this card on the field."
  | .make c n => s!"Make {many_ n (r.nameOf c) (r.nameOf c)}." | .give c n => s!"Get {many_ n (r.nameOf c) (r.nameOf c)} in your hand."
  | .mana n => s!"Get {n} {w.mana} this turn." | .summons n => s!"Play {many_ n "more unit" "more units"} this turn."
  | .banish => s!"Send {t} into {w.exile}." | .shuffle => s!"Return {t} to the deck." | .seize x => s!"Take control of {t}{if x == .stay then "" else " " ++ x.text}."
  | .turn p => s!"{if aim == .none then "This turns" else s!"Turn {t}"} to {p.text}." | .tuck => s!"Put {t} below this."
  | .mark k n => s!"Put {n} {(w.keys.lookup k).getD "mark"} on this."
  | .lend a h x f y => (if aim == .none then "This gets " else s!"Give {t} ") ++ join ([signed a "attack",signed h "defense"] ++ x.list ++ f.map fun (k,n) => signed n ((w.keys.lookup k).getD "fact")) ", " ++ s!" {y.text}."
  | .lendBy c a h y => (if aim == .none then "This gets " else s!"Give {t} ") ++ join [signed a "attack",signed h "defense"] ", " ++ s!" for each {c.text r w} {y.text}."
  | .times n k y => (if aim == .none then "The attack and defense of this" else s!"The attack and defense of {t}") ++ s!" become {if n = 0 then "zero" else if k = 1 then s!"{n} times as high" else s!"{n}/{k} of now"} {y.text}."
  | .lendAll s f a h x y => s!"Give {s.units}{if f == default then "" else s!" ({f.text r w})"} " ++ join ([signed a "attack",signed h "defense"] ++ x.list) ", " ++ s!" {y.text}."
  | .wear => s!"Put this onto {t}."
  | .build k z w_ => s!"Build a card by {(w.recipes.lookup k).getD s!"recipe {k}"} with parts from your {join (z.map (·.text w)) " and "}{if w_ == .own then "" else ", also with units of the other player"}."
  | .mill s n => s!"{s.people r}: {many_ n "card" "cards"} from the deck to the {w.grave}." | .lock s b y => (b.text (s.people r) w r).replace "." s!" {y.text}."
  | .wait _ n => (if n = 0 then "At the end of the turn:" else s!"At the end of the turn after {many_ n "more turn" "more turns"}:")
  | .roll l => s!"By chance, one of {l.length} follows:" | .enlist => s!"Play {t} at once." | .quiet => s!"Cancel what {t} does." | .twist _ => s!"In place of its own text, {t} does this:" | .halt => "Stop the attack." | .cease => "End the battle." | .divert => s!"The attack goes to {t}."
  | .stack x => s!"Put {t} {if x then "on top" else "at the bottom"} of the deck." | .peek n secret s => s!"{if secret then "Look at" else "Show"} {many_ n "card" "cards"} on top of {s.say r "your deck" "the enemy deck" "each deck"}." | .sink n => s!"Put {many_ n "card" "cards"} from the top of your deck at its bottom."
  | .rise => "This becomes a unit." | .mount => s!"This wears {t}."
  | .per c e => s!"For each {c.text r w}: {e.text aim r w picks}"
  | .on i e => s!"{(["First","Second","Third"][i]?).getD s!"Target {i+1}"}: {e.text (match aim with | .pair x y => if i = 0 then x else y | x => x) r w}"
  | .visit => "Put this card on the field of the enemy." | .shift => s!"Move {if aim == .none then "this" else t} to another free place." | .cede => s!"The enemy takes control of {t}." | .lay p => s!"Put {t} on the field in {join (p.map Pose.text) " or "}."
  | .place => s!"Put {t} face up to your spells and traps." | .plant now => s!"Put {t} face down to your spells and traps.{if now then " It can work this turn." else ""}"
  | .outlaw s y => s!"{s.people r} cannot use {t}, and it does nothing, {y.text}."
  | .vow _ y => s!"{y.text.capitalize}:" | .become f y => (if aim == .none then "This becomes " else s!"{t} becomes ".capitalize) ++ join (f.map fun (k,n) => ({key := k,least := n,most := n} : Range).text w) " and " ++ s!" {y.text}."
  | .copy y => s!"This has the abilities of {t} {y.text}." | .morph n => s!"Turn {t} into {r.nameOf n}." | .markOn k n => s!"Put {n} {(w.keys.lookup k).getD "mark"} on {t}."
  | .ready => s!"{if aim == .none then "This" else t} can attack again." | .dull y => s!"The other spells and traps in this column do nothing, {y.text}." | .again => "You have one more turn after this one." | .show => s!"Show {t}." | .halve s => s!"{s.people r} lose half of the life."
  | .model n c => s!"Make {r.nameOf n} with attack and defense equal to each {c.text r w}."
  | .next _ => "Then:" | .sweep s => s!"Destroy all spells and traps of {s.say r "yours" "the enemy" "both players"}." | .win => "You win."
  | .deny => s!"Stop {t}."
  | .each e => s!"Against each enemy in turn: {e.text aim r w picks}" | .theirs e => s!"The enemy does this: {e.text aim r w picks}" | .chosen => s!"Choose {if picks.1 = picks.2 then toString picks.1 else s!"{picks.1} to {picks.2}"} of the {match aim with | .modes l => l.length | _ => 0} that follow:"
  | .vanish => s!"{t.capitalize} leaves the game face down." | .shed => s!"Discard {t}." | .bind back => s!"This and {t} belong together. If this leaves, the unit {if back then "returns to its owner" else "falls"}."
  | .equal c h y => (if aim == .none then "The " else s!"{t}: The ".capitalize) ++ (if h then "health" else "attack") ++ s!" becomes {match c with | .just n => toString n | c => s!"the number of: {c.text r w}"}{if h then "" else " " ++ y.text}."
  | .discover n f _ own => s!"Chance shows {n} {f.text r w n} {own.elim "of all cards" fun z => s!"from your {z.text w}"}. Choose one of them:"
  | .price n => s!"Change the cost of {t} by {signed n w.mana}." | .thrift f n => s!"The next {f.text r w} that you play this turn costs {signed n w.mana}."
  | .fix x n => s!"{x.say r "Your life is" "The life of the enemy is" "The life of both players is"} {n} now."
  | .split n x => s!"{n} times 1 damage, each to a target by chance among {x.say r "your side" "the enemies" "all units and players"}." | .counter => "That spell does nothing."
  | .clone z => (match z with | .field => s!"Put a copy of {t} on your field." | .deck => s!"Put a copy of {t} into your deck." | _ => s!"Take a copy of {t} into your hand.")
  | .mend n => s!"Give {t} {n} health back." | .armor n => s!"Get {n} armor."
  | .splash s n => s!"{n} damage to all other {s.say r "units of yours and you" "enemies" "units and players"}."
  | .flank e => s!"The units beside {if aim == .none then "this" else "it"}: {(e.text (.kept .field) r w).capitalize}" | .blank => s!"{if aim == .none then "This" else t.capitalize} loses its text, its traits and all changes."
  | .unlearn x => s!"{if aim == .none then "This" else t.capitalize} loses {join x.list ", "}." | .bestow _ => s!"{if aim == .none then "This" else t.capitalize} gets this ability:"
  | .crystals n => s!"You have {n.natAbs} {if n < 0 then "less" else "more"} {w.mana} in each later turn." | .invert => s!"Swap attack and {if r.clash then "defense" else "health"} of {if aim == .none then "this" else t}." | .mimic => s!"This becomes a copy of {t}."
  | .gain k n => s!"Get {n} {(w.keys.lookup k).getD "mark"}." | .lure => s!"That spell aims at {t}." | .rule k => (r.customs[k]?).elim "?" (·.words)
  | .brew l => s!"Get {join (l.map fun c => s!"1 {yieldText r w [c]}") " and "} {w.mana} this turn." | .tire => s!"{if aim == .none then "This" else t.capitalize} rests."
  | .swell a h => (if aim == .none then "This gets " else s!"Give {t} ") ++ join [signed a "attack",signed h "health"] ", " ++ " this turn."
  | .smite n => s!"{n} strike damage to {if aim == .none then "the enemy front unit" else t}." | .ail x => s!"{t.capitalize} is {x.text}." | .cure => s!"{if aim == .none then "This" else t.capitalize} gets well."
  | .lead => s!"{t.capitalize} goes to the front." | .unload n => s!"{many_ n "card" "cards"} that give color {if n = 1 then "goes" else "go"} from below {if aim == .none then "this" else t} to the {w.grave}."
  | .feed => s!"Of {t}, the first goes below the second." | .flow n => s!"{many_ n "card" "cards"} that give color {if n = 1 then "goes" else "go"} from the first to the second of {t}."
  | .raise => s!"Of {t}, the first grows onto the second, also if a card between both is missing." | .claim n => s!"Take {many_ n "prize" "prizes"}."
  | .brawl => (match aim with | .pair .. => s!"Of {t}, each" | _ => s!"This and {t} each") ++ " damages the other with its attack." | .sow n => s!"You can play {many_ n "more card" "more cards"} that give {w.mana} this turn."
  | .toss 0 _ => "Throw a coin until it fails. Then, with each head as a paid card:"
  | .toss n _ => s!"Throw {many_ n "coin" "coins"}. Then, with each head as a paid card:"
  | .owe n => s!"Get {n} less {w.mana} next turn." | .hollow s y => s!"{s.people r}: the effects of {t} do nothing {y.text}."

/-- One sentence group for an ability: once, moment, condition, cost and effects. -/
def Ability.text (a : Ability) (kind : Kind) (r : Rules) (w : Words) : String :=
  join ([if !a.once then "" else if a.each then "Once a turn for each." else (a.share.elim "Once a turn." fun k => s!"Once a turn, group {k}."),(if a.strike then "Strike:" else a.moment.text kind a.source w r),if a.fuel.isEmpty then "" else s!"With {huesText r w a.fuel} below this.",a.batch.elim "" fun k => s!"Only one of group {k} in a turn.",
    if a.other then "The enemy chooses" ++ (if a.may then " and can refuse." else ".") else if a.may then "You may do this." else "",
    if a.beats.isEmpty then "" else "In a fight it works " ++ join (a.beats.map Beat.text) " or " ++ ".",if a.forever then "Only once in the duel." else "",if a.lone then "Once on a chain." else "",if a.hush then "No answer." else "",if a.dormant then "Only after a card gives this." else "",if a.sure then "Nothing cancels this." else "",if a.proven then "The conditions must hold again when it works." else "",
    if a.aged then s!"Not in the turn in which it went to the {w.grave}." else "",if a.prompt then "Only if nothing else happened since." else "",if a.hasty then "Also in the turn in which you set it." else "",if (a.speed.getD 2) = 2 then "" else s!"Speed {a.speed.getD 2}.",if a.late then "Choose when it works." else "",if a.blind then "Chance chooses." else "",
    (a.even.elim "" fun (x,y) => let sum (l : List Count) := if l.isEmpty then "nothing" else join (l.map (·.text r w)) " plus "; s!"The number of targets is each {sum x}, minus each {sum y}."),
    if a.needs.isEmpty then "" else "If " ++ join (a.needs.map (·.text r w)) " and " ++ ":",
    if a.pays.isEmpty then "" else "Pay " ++ join (a.pays.map (·.text r w)) " and " ++ "."] ++ (if a.does.isEmpty then ["This turns face up."] else a.does.map (·.text a.aim r w a.picks))) " "

/-- A lasting effect in words. -/
def Aura.text (x : Aura) (r : Rules) (w : Words) : String :=
  let who := match x.reach with
    | .self => (if x.filter == default then "This" else s!"This, if it is a {x.filter.text r w}") | .beside => s!"Units beside this{if x.filter == default then "" else s!" ({x.filter.text r w})"}" | .wearer => "The unit that wears this" | .pointed => s!"Units to which this points{if x.filter == default then "" else s!" ({x.filter.text r w})"}"
    | .all | .others => (if x.reach == Reach.others then "Other: " else "") ++ x.whose.units ++ if x.filter == default then "" else s!" ({x.filter.text r w})"
  let gain := join ([signed x.retreat "for a retreat",signed x.fuel "color for strikes",signed x.attack "attack",signed x.defense "defense",signed x.health "health"] ++ x.traits.list ++ x.facts.map fun (k,n) => signed n ((w.keys.lookup k).getD "fact")) ", "
  join [if x.source == .field || x.source == .stand then "Always:" else s!"In the {x.source.text w}:",if x.needs.isEmpty then "" else "If " ++ join (x.needs.map (·.text r w)) " and " ++ ":",
    if gain == "" then "" else s!"{who}: {gain}{x.by_.elim "" fun c => s!" for each {c.text r w}"}.",join (x.bans.map (·.text (x.whose.people r) w r)) " ",
    if x.opens then s!"{x.whose.people r} can answer with a {x.filter.text r w} from the hand." else "",join (x.keeps.map fun k => s!"{who}: {if k.all then "feels no" else "safe from"} {k.whose.say r "your " "enemy " ""}{if k.fight then "fights" else "effects"}{if k.filter == default then "" else s!" of a {k.filter.text r w}"}.") " ",x.rule.elim "" (fun k => (r.customs[k]?).elim "?" (·.words)),if x.power = 0 then "" else s!"Damage by the effect of a {x.filter.text r w}: {signed x.power "point"}{x.by_.elim "" fun c => s!" for each {c.text r w}"}.",if let some m := x.twice then s!"Texts of a {x.filter.text r w} work two times: {match m with | .leave => "when it falls" | .play => "when you play it" | _ => "when it arrives"}." else "",if x.cost = 0 then "" else s!"Each {x.filter.text r w} in the hand of {x.whose.say r "yours" "the enemy" "a player"} costs {signed x.cost w.mana}{x.by_.elim "" fun c => s!" for each {c.text r w}"}{if x.floor = 0 then "" else s!", but not less than {x.floor}"}."] " "

/-- A recipe in words. -/
def Recipe.text (x : Recipe) (r : Rules) (w : Words) : String :=
  let part (p : Part) := (if p.least = p.most then toString p.least else s!"{p.least} to {p.most}") ++ " " ++ p.filter.text r w p.most ++ (p.whose.say r "" " of the enemy" " of any player") ++ if p.zones.isEmpty then "" else " from your " ++ join (p.zones.map (·.text w)) " or "
  let key (k : Nat) := (w.keys.lookup k).getD "fact"
  let sum := if x.least = x.most then toString x.least else if x.most = 1000000 then s!"{x.least} or more" else s!"{x.least} to {x.most}"
  join [(w.recipes.lookup x.key).getD (if x.key = 0 then "Build" else s!"Recipe {x.key}") ++ ":",if x.needs.isEmpty then "" else "If " ++ join (x.needs.map (·.text r w)) " and " ++ ":",join (x.parts.map part) " + ",
    match x.tally with | .count => (if x.least = 0 && x.most = 1000000 then "" else s!", {sum} in all") | .sum k => s!", {key k} {sum} in all" | .either k => s!", {sum} in all, and each counts 1 or its {key k}",
    x.same.elim "" fun k => s!", all with the same {key k}",if x.apart then ", all different cards" else "",x.rule.elim "" fun k => ", " ++ (r.customs[k]?).elim "?" (·.words),
    (match x.fate with | .grave => s!". They go to the {w.grave}." | .below => if x.heap then ". They go below this with all cards below them." else ". They go below this." | .exile => s!". They go into {w.exile}." | .deck => ". They return to the deck.") ++ if x.once then " Once a turn." else ""] " "
    |>.replace " ," "," |>.replace " ." "."

/-- The rules text of a card: traits, additional costs and abilities, one paragraph each. A mana cost, attack and health stand in the frame of the card and not here. -/
def Card.text (c : Card) (r : Rules) (w : Words := {}) : List String :=
  (if c.traits.list.isEmpty then [] else [join c.traits.list ", " ++ "."]) ++
  (if c.pays.isEmpty then [] else ["To play it, pay " ++ join (c.pays.map (·.text r w)) " and " ++ "."]) ++
  (match c.stay with | .gone => [] | .stands => ["This stays on the table."] | .worn => ["This stays on its unit."] | .ground => ["This is the ground."] | .secret => ["Secret: this lies face down until it works."]) ++ (c.scale.elim [] fun n => [s!"Scale {n}."]) ++
  (if c.also.isEmpty then [] else [s!"This counts as {join (c.also.map r.nameOf) " and "}."]) ++ (if c.sure then ["Nothing stops its arrival."] else []) ++ (if c.hushed then ["No answer to its arrival."] else []) ++ (c.joins.elim [] fun f => [s!"This can be a part only for a {f.text r w}."]) ++ (c.triumph.elim [] fun (z,l) => [s!"With this in your {z.text w} you win{if l.isEmpty then "" else " if " ++ join (l.map (·.text r w)) " and "}."]) ++
  (if c.hues.isEmpty then [] else [s!"The cost needs {huesText r w c.hues}."]) ++ (if c.yields.isEmpty then [] else [s!"This gives {c.gush} {yieldText r w c.yields}{if c.ground then "" else " when it rests"}."]) ++ (c.base.elim [] fun k => [s!"Put this onto {r.nameOf k}."]) ++
  (c.weak.map fun (k,times,plus) => s!"Strikes of {yieldText r w [k.toNat]}: {join [if times = 1 then "" else s!"times {times}",signed plus "damage"] ", "}.") ++ (if r.lead && c.kind == .unit then [s!"Retreat: {c.retreat}."] else []) ++ (if c.prize = 1 then [] else [s!"The other player takes {many_ c.prize "prize" "prizes"} for this."]) ++
  c.recipes.map (·.text r w) ++ c.auras.map (·.text r w) ++ c.abilities.map (·.text c.kind r w)

def Card.words (c : Card) (r : Rules) (w : Words := {}) : Nat := ((c.text r w).map fun s => ((s.splitOn " ").filter (· != "")).length).sum

/-- Lines in a text box with this many characters for each line. A word does not break. -/
def Card.lines (c : Card) (r : Rules) (width : Nat) (w : Words := {}) : Nat :=
  ((c.text r w).map fun s => ((s.splitOn " ").foldl (init := (1,0)) fun ((n,used) : Nat × Nat) x =>
    if used = 0 then (n,x.length) else if used+1+x.length ≤ width then (n,used+1+x.length) else (n+1,x.length)).1).sum

/-- What the engine does with a card, without its name, rarity, number of copies and place in a release. -/
def Card.meaning (c : Card) : Card := {c with name := "",rank := 0,wave := 0,copies := 0,worth := 0}

/-- Pairs of cards with equal words and an equal frame that do different things in the engine. Then one of the texts hides something. The frame shows the kind, the cost, attack, defense, health, facts, arrows and,
with a name for it, the clan. -/
def Rules.unclear (r : Rules) (w : Words := {}) : List (String × String) :=
  let face (c : Card) := (c.kind,c.cost,c.attack,c.defense,c.health,c.facts,c.arrows,c.gated,(w.clans.lookup c.clan).getD "",c.vault,c.plain,c.text r w)
  let l := (r.cards.toList.map fun c => (c,face c)).zipIdx
  l.flatMap fun ((a,x),i) => l.filterMap fun ((b,y),j) => if i < j && x == y && a.meaning != b.meaning then some (a.name,b.name) else none

/-- Ideas that a player must know to read a card. -/
inductive Idea where
  | trait (name : String)
  | moment (name : String)
  | effect (name : String)
  | cost | condition | cover | vault | grave | exile | support | lasting | recipe | arrows | scale
  deriving Repr, DecidableEq, Inhabited

def Effect.idea : Effect → String
  | .hurt _ | .hurtAll .. | .burn _ | .burnBy .. => "damage" | .heal _ | .bleed _ => "life" | .draw _ => "draw" | .drop _ => "discard" | .destroy | .destroyAll _ => "destroy" | .bounce => "return"
  | .grow .. | .growAll .. => "grow" | .call | .arrive | .restore => "bring" | .take | .bury => "search" | .make .. | .give .. => "make" | .mana _ => "more mana" | .summons _ => "more units" | .deny => "deny"
  | .banish => "exile" | .shuffle => "return" | .seize _ => "control" | .turn _ => "turn" | .tuck => "below" | .mark .. => "marks" | .lend .. | .lendAll .. => "grow" | .wear => "wear" | .build .. => "build" | .mill .. => "mill"
  | .lock .. => "lock" | .next _ => "then" | .sweep _ => "destroy" | .win => "win"
  | .lendBy .. | .times .. => "grow" | .wait .. => "later" | .roll _ => "chance" | .enlist => "bring" | .quiet | .twist _ => "deny" | .halt | .cease | .divert => "stop an attack" | .stack _ | .peek .. | .sink _ => "order of the deck" | .rise => "bring" | .mount => "wear"
  | .per _ e | .on _ e | .theirs e | .each e | .flank e => e.idea | .mend _ => "life" | .armor _ => "armor" | .splash .. => "damage" | .blank | .unlearn _ => "silence" | .bestow _ | .mimic => "change" | .crystals _ => "more mana" | .invert => "grow" | .gain .. => "marks" | .lure => "control" | .rule _ => "special" | .chosen => "choose" | .vanish => "exile" | .shed => "discard" | .bind _ => "bond" | .equal .. => "grow" | .discover .. => "discover" | .clone _ => "make" | .owe _ => "less mana" | .hollow .. => "lock"
   | .shift => "move" | .visit | .cede => "control" | .lay _ => "bring" | .place | .plant _ => "set" | .outlaw .. | .dull _ => "lock" | .vow .. => "later" | .become .. => "grow" | .copy _ | .morph _ => "change" | .markOn .. => "marks"
  | .feed | .flow _ => "below" | .raise => "grow" | .claim _ => "prize" | .brawl => "damage" | .sow _ => "more mana"
  | .brew _ => "more mana" | .swell .. => "grow" | .tire => "rest" | .smite _ => "strike" | .ail _ | .cure => "ails" | .lead => "front" | .unload _ => "below" | .toss .. => "chance"
  | .price _ | .thrift .. => "cost" | .fix .. => "life" | .split .. => "damage" | .counter => "deny"
  | .ready => "attack again" | .again => "more turns" | .show => "show" | .halve _ => "life" | .model .. => "make"

def Moment.idea : Moment → Option String
  | .play => none | .enter => some "arrives" | .leave => some "falls" | .dawn | .dusk => some "turn" | .ally | .fall | .cast => some "watch" | .act => some "use" | .answer _ => some "answer" | .when .. => some "when" | .follow => none | .instead .. | .brink => some "save"

def Ability.ideas (a : Ability) : List Idea :=
  (a.moment.idea.toList.map Idea.moment) ++ (if a.needs.isEmpty then [] else [Idea.condition]) ++ (if a.pays.isEmpty then [] else [Idea.cost]) ++
  (if a.source == .set then [Idea.cover] else if a.source == .grave || (a.aim matches .card .grave ..) then [Idea.grave] else []) ++ a.does.map fun e => Idea.effect e.idea

def Card.ideas (c : Card) : List Idea :=
  (c.traits.list.map Idea.trait ++ (if c.vault then [Idea.vault] else []) ++ (if c.pays.isEmpty then [] else [Idea.cost]) ++ (if c.stay == .gone then [] else [Idea.support]) ++ (if c.auras.isEmpty then [] else [Idea.lasting]) ++
    (if c.recipes.isEmpty then [] else [Idea.recipe]) ++ (if c.arrows.isEmpty then [] else [Idea.arrows]) ++ (if c.scale.isNone then [] else [Idea.scale]) ++ c.abilities.flatMap Ability.ideas).eraseDups

/-- New ideas in each lesson, if a lesson shows these cards after the lessons before it. -/
def newIdeas (r : Rules) (lessons : List (List Nat)) : List (List Idea) :=
  (lessons.foldl (init := (([] : List Idea),([] : List (List Idea)))) fun (known,out) l =>
    let now := (l.flatMap fun c => (r.cards[c]?).elim [] (·.ideas)).eraseDups.filter (!known.contains ·)
    (known ++ now,now :: out)).2.reverse

end Gamelib.CardDuel
