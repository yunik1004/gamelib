import Gamelib.Simulation.CardDuel.Play
import Gamelib.Verification.Balance.TurnFlow

/-! Check the tables of a duel before anybody plays: broken cards, a proved limit for the moves of one turn, and cards that can feed each other without an end. -/

namespace Gamelib.CardDuel

private def Effect.needsAim : Effect → Bool | .per _ e | .theirs e | .each e => e.needsAim | .feed | .flow _ | .raise | .brawl | .ail _ | .lead | .tire | .mend _ | .mimic | .lure | .chosen | .vanish | .shed | .bind _ | .clone _ | .hollow .. | .price _ | .on .. | .cede | .lay _ | .place | .plant _ | .outlaw .. | .copy _ | .morph _ | .markOn .. | .show | .hurt _ | .destroy | .bounce | .call | .take | .bury | .deny | .banish | .shuffle | .seize _ | .tuck | .wear | .quiet | .twist _ | .enlist | .divert | .stack _ | .mount | .restore => true | _ => false
private def Count.reads : Count → Bool | .force | .wall | .fact _ => true | _ => false
private def Effect.usesAim : Effect → Bool | .swell .. | .smite _ | .cure | .unload _ | .grow .. | .lend .. | .lendBy .. | .times .. | .turn _ | .shift | .become .. | .ready | .equal .. | .splash .. | .blank | .unlearn _ | .bestow _ | .invert | .rule _ => true | .theirs e | .each e | .flank e => e.usesAim | .per c e => e.usesAim || c.reads | .model _ c => c.reads | e => e.needsAim

/-- The step inside `per`, `on`, `each` and `theirs`. -/
private def Effect.core : Effect → Effect | .per _ e | .on _ e | .theirs e | .each e | .flank e => e.core | e => e

/-- Another ability of the same card goes on after this step. -/
private def follows : Effect → Bool | .next _ | .wait .. | .roll _ | .toss .. | .discover .. | .chosen | .bestow _ | .twist _ => true | _ => false

/-- A design uses these cards or rules, but the flows of one turn do not know them. Then no limit is proved for a turn. -/
def Rules.uncharted (r : Rules) : List String :=
  let aimed (a : Ability) : Bool := (a.aim matches .every .. | .rest .. | .pair .. | .named _ | .lane _) || (a.moment matches .instead ..) || (a.aim matches .thing _) || (a.aim matches .card _ _ .foe) || (a.aim matches .card _ _ .rival) || (a.aim matches .card _ _ .both) || (a.aim matches .card .exile ..) || a.picks != (1,1) || a.even.isSome || a.other ||
    (a.aim matches .front _ | .bench ..) || a.strike || !a.fuel.isEmpty || a.batch.isSome || a.pays.any (· matches .tap | .tint .. | .surge .. | .unload .. | .wound _) || (a.aim matches .top .. | .kept _ | .fighter _ | .support .. | .origin | .offered | .modes _ | .this | .newest | .tops _) || a.blind || a.pays.any (· matches .many .. | .total .. | .summon | .vanish .. | .force _ | .lot .. | .spend .. | .rule _)
  let rec newer : Effect → Bool := fun
    | .each e => newer e || (e matches .call | .take | .bury | .arrive)
    | .feed | .flow _ | .raise | .claim _ | .brawl | .sow _ | .brew _ | .swell .. | .tire | .smite _ | .ail _ | .cure | .lead | .unload _ | .toss ..
    | .banish | .shuffle | .seize _ | .lendBy .. | .times .. | .wait .. | .roll _ | .quiet | .twist _ | .enlist | .halt | .cease | .divert | .stack _ | .peek .. | .sink _ | .rise | .mount | .restore | .turn _ | .tuck | .mark .. | .lend .. | .lendAll .. | .wear | .build .. | .mill .. | .lock .. | .next _ | .sweep _
    | .shift | .per .. | .on .. | .visit | .cede | .lay _ | .place | .plant _ | .outlaw .. | .dull _ | .vow .. | .become .. | .copy _ | .morph _ | .markOn .. | .ready | .again | .show | .halve _ | .model ..
    | .theirs _ | .chosen | .vanish | .shed | .bind _ | .equal .. | .discover .. | .clone _ | .owe _ | .hollow .. | .price _ | .thrift .. | .fix .. | .split .. | .counter | .mend _ | .armor _ | .splash .. | .flank _ | .blank | .unlearn _ | .bestow _ | .crystals _ | .invert | .mimic | .gain .. | .lure | .rule _ => true | _ => false
  let paid : Pay → Bool | .total .. | .summon | .banish .. | .detach _ | .unmark .. | .half | .top .. | .show .. | .deck .. | .prey .. | .many .. | .vanish .. | .force _ | .lot .. | .spend .. | .rule _ | .use .stand .. | .use .set .. => true | _ => false
  (r.cards.toList.filter fun c => c.stay != .gone || c.ground || !c.yields.isEmpty || c.base.isSome || !c.hues.isEmpty || !c.auras.isEmpty || !c.recipes.isEmpty || c.scale.isSome || c.traits.double || c.traits.gear || c.traits.rush || c.pays.any paid ||
    c.abilities.any fun a => (a.moment matches .when ..) || a.source == .stand || a.source == .exile || a.each || a.share.isSome || aimed a || a.pays.any paid || a.does.any newer).map (·.name)

/-! ## Faults of the tables

Each check names a fault and the condition that shows it. The checks of one function belong together. -/

private abbrev Faults := StateM (Array String) Unit
private def fault (text : String) (found : Bool) : Faults := if found then modify (·.push text) else pure ()

/-- A card can come into play and has at most one text for it. -/
private def Card.playFaults (r : Rules) (c : Card) : Faults := do
  fault "has no health" (c.kind == .unit && c.health = 0)
  fault "has two texts for its play" (1 < (c.at .play).length)
  fault "answers, but the rules have no chain" (!r.chain && c.abilities.any (·.moment matches .answer _))
  fault "is a trap without an answer" (c.kind == .trap && !c.abilities.any (fun a => a.source == .set && a.moment matches .answer _))
  -- A card that a player uses from the hand as an answer.
  let quick := c.abilities.any fun a => a.source == .hand && a.moment matches .answer _
  fault "is a spell without a text" (c.kind == .spell && c.stay == .gone && (c.at .play).isEmpty && !quick && !c.abilities.any (·.source == .set))
  fault "costs more than the most mana" (0 < r.mana && r.mana < c.cost && !r.cards.any (fun x => x.auras.any (·.cost < 0) || x.abilities.any (·.does.any fun e => match e.core with | .price n | .thrift _ n => n < 0 | _ => false)))
  fault "can never come into play" ((c.vault || !c.plain) && !(quick && c.kind == .spell && !c.vault) && !c.abilities.any (fun a => a.source == .vault || a.does.contains .arrive || a.does.contains .visit) && c.recipes.isEmpty && c.scale.isNone && 0 < c.copies)
  fault "acts from the vault, but it belongs to the deck" (c.abilities.any fun a => a.source == .vault && !c.vault)

/-- An ability has an effect and the targets that it needs. -/
private def Ability.aimFaults (c : Card) (a : Ability) : Faults := do
  fault "has an ability without an effect" (a.does.isEmpty && c.stay == .gone)
  fault "has an effect without a target" (a.does.any (·.needsAim) && a.aim == .none)
  fault "asks for a target without an effect for it" (a.aim != .none && !a.does.any (·.usesAim) && !a.does.any (fun | .next _ | .wait .. | .roll _ | .toss .. => true | _ => false))
  fault "moves a card but does not name its zone" ((a.does.any fun | .call | .take | .restore => true | _ => false) && !(a.aim matches .card .. | .top .. | .kept _ | .every .. | .rest .. | .pair .. | .offered | .tops _))
  fault "plays a unit, but it does not aim at the own hand" (a.does.contains .enlist && !(a.aim matches .card .hand _ .own | .every .hand _ .own _))
  fault "looks for an event without an answer" ((a.aim matches .event | .origin) && !(a.moment matches .answer _ | .when .. | .follow | .instead ..))
  fault "waits on the table for something that finds it in another zone" ((match a.moment with | .when what true .. => [Happening.buried,.exiled,.found,.stored,.discarded,.milled,.drawn,.returned].contains what && (a.source matches .field | .set | .stand) | _ => false))

/-- The rules have the mana, the colors and the front unit that an ability uses. -/
private def Ability.supplyFaults (r : Rules) (a : Ability) : Faults := do
  fault "saves its player, but it has a target or the rules do not watch" (a.moment == .brink && (a.aim != .none || !r.watch))
  fault "stops a spell, but it does not wait for one, or the rules have a chain" (a.does.contains .counter && (r.chain || !(a.moment matches .when .casts false ..)))
  fault "changes a cost, but the rules have no mana or do not watch" (a.does.any (· matches .price _ | .thrift ..) && (r.mana = 0 || !r.watch))
  fault "counts health, but the rules have a clash" (r.clash && ((a.moment matches .when .hurt .. | .when .mended ..) || a.does.any (·.core matches .mend _)))
  fault "changes the mana, but the rules have none" ((a.pays.any (· matches .mana _) || a.does.any (·.core matches .crystals _)) && !r.paid)
  fault "needs colors, but the rules have no sources of mana" ((a.pays.any (· matches .tint ..) || a.does.any (·.core matches .brew _)) && !r.sources)
  fault "changes the mana, but the rules have none" (a.pays.any (· matches .surge ..) && !r.paid)
  fault "needs a front unit, but the rules have none" ((a.strike || !a.fuel.isEmpty || (a.aim matches .front _ | .bench ..) || a.does.any (·.core matches .smite _ | .ail _ | .lead | .claim _) || a.needs.any (·.front.isSome)) && !r.lead)

/-- An ability moves cards and gives abilities in a way that the rules allow. -/
private def Ability.moveFaults (r : Rules) (c : Card) (a : Ability) : Faults := do
  fault "moves a card to a unit, but its pair of targets does not fit" (a.does.any (·.core matches .feed | .flow _ | .raise) && !(match a.aim,a.does.any (·.core matches .flow _),a.does.any (·.core matches .raise) with | .pair (.unit ..) (.unit ..),true,false => true | .pair (.card .hand ..) (.unit ..),false,true => true | .pair (.card ..) (.unit ..),false,false | .pair (.top ..) (.unit ..),false,false => true | _,_,_ => false))
  fault "lets a player play more cards that give mana, but the rules have none" (a.does.any (·.core matches .sow _) && !(r.sources || r.lead))
  fault "lets units damage each other, but the rules have a clash" (a.does.any (·.core matches .brawl) && r.clash)
  fault "has a strike or colors that no unit uses in its turn" ((a.strike || !a.fuel.isEmpty) && (a.moment != .act || a.source != .field))
  fault "rests, but it is not on the table" (a.pays.contains .tap && !(a.source matches .field | .stand))
  fault "goes on with an ability that it does not have" (a.does.any (fun | .toss _ k => (c.abilities[k]?).all (·.moment != .follow) | _ => false))
  fault "gives an ability that a unit cannot use" (a.does.any (fun e => match e.core with | .bestow k => (c.abilities[k]?).all fun x => x.source != .field || (x.moment matches .play | .enter | .follow | .instead .. | .brink) | _ => false))

/-- An ability names a rule of the design, and starts at a moment and in a zone in which it can start. -/
private def Ability.timingFaults (r : Rules) (c : Card) (a : Ability) : Faults := do
  let missing (k : Nat) : Bool := r.customs.size ≤ k
  fault "names a rule that the design does not have" (a.does.any (fun e => match e.core with | .rule k => missing k | _ => false) || (a.pays ++ c.pays).any (fun | .rule k => missing k | _ => false) || a.needs.any (·.rule.any missing) || (match a.moment with | .when (.rule k) .. => missing k | _ => false))
  fault "has a rule without a target" (a.aim == .none && a.does.any (fun | .rule k => (r.customs[k]?).any (·.aims) | _ => false))
  fault "moves a unit, but the rules have no places" (a.does.any (·.core matches .shift) && r.spots.isEmpty)
  fault "names a rule that the design does not have" (a.does.any (fun e => match e.core with | .lock _ (.rule k) _ => missing k | _ => false))
  fault "moves the aim of a spell, but it does not wait for one, or the rules have a chain" (a.does.contains .lure && (r.chain || !(a.moment matches .follow | .when .casts false ..)))
  fault "has a dormant ability that nothing gives" (a.dormant && !(r.cards.any fun x => x.name == c.name && x.abilities.any fun y => y.does.any fun e => match e.core with | .bestow k => (x.abilities[k]?).any (· == a) | _ => false))
  fault "has a text for its play outside the hand" (a.moment == .play && a.source != .hand)
  fault "answers from a cover but is no trap" ((a.moment matches .answer _) && a.source == .set && c.kind != .trap && !(r.poses && c.kind == .spell))
  fault "answers from the hand and does not leave it" ((a.moment matches .answer _) && a.source == .hand && c.kind != .unit && !r.linger && !a.pays.contains .self)
  fault "makes an unknown card" (a.does.any fun e => match e.core with | .make k _ | .model k _ | .morph k => !(r.cards[k]?).any (·.kind == .unit) | .give k _ => r.cards.size ≤ k | _ => false)
  fault "listens outside the field" (!(match a.moment,a.source with | .play,_ | .act,_ | .answer _,_ | .when ..,_ | .instead ..,_ | .brink,_ | .follow,_ => true | _,z => z == .field || (z == .stand && c.stay != .gone)))

/-- An ability answers, waits and chooses in a way that a player can follow. -/
private def Ability.choiceFaults (r : Rules) (c : Card) (a : Ability) : Faults := do
  fault "answers inside a fight, but the rules have no parts of a fight" (!a.beats.isEmpty && !r.beats)
  fault "answers a fight without naming its part" ((match a.moment with | .answer l => l.contains .fight && a.beats.isEmpty | _ => false))
  fault "becomes a unit but does not stay on the table" (a.does.contains .rise && (c.kind == .unit || c.stay == .gone))
  fault "needs targets of another ability, but none starts it" ((a.aim matches .kept _ | .rest ..) && !c.abilities.any (·.does.any follows))
  fault "saves a card and asks for a target" ((a.moment matches .instead ..) && a.aim != .none)
  fault "waits for a turn in the grave but works in another zone" (a.aged && a.source != .grave)
  fault "has a pair of targets from two zones of cards" ((match a.aim with | .pair (.card x ..) (.card y ..) => x != y | .pair (.pair ..) _ | .pair _ (.pair ..) => true | _ => false))
  if let .modes l := a.aim then
    fault "chooses among abilities that do not follow, that cost something or that choose again" (l.isEmpty || l.any (fun k => (c.abilities[k]?).all fun x => x.moment != .follow || !x.pays.isEmpty || (x.aim matches .modes _) || x.picks != (1,1) && x.other))
    fault "chooses among abilities but does not run them alone" (!a.does.contains .chosen || a.does.any (fun e => e.usesAim && e != .chosen))
  else fault "runs chosen abilities without a choice" (a.does.contains .chosen)
  fault "discovers cards, but no ability takes one of them" (a.does.any (fun | .discover n _ k => n = 0 || !(c.abilities[k]?).any (fun x => x.moment == .follow && x.aim == .offered) | _ => false))
  fault "binds a unit but does not stay on the table" (a.does.any (· matches .bind _) && (c.kind == .unit || c.stay == .gone))
  fault "leaves a choice to chance that nobody has" (a.blind && (a.other || a.aim matches .none | .every .. | .rest .. | .kept _ | .modes _))

/-- A player can pay for an ability, and the columns, counts and stages that it names exist. -/
private def Ability.costFaults (r : Rules) (c : Card) (a : Ability) : Faults := do
  fault "has a cost that nobody can pay" ((a.pays ++ c.pays).any (fun | .many _ x y _ => y < x | .total z _ x y _ => y < x || x = 0 || z == .deck | .summon => r.summons = 0 | .lot z x y _ => y < x || (z matches .field | .set | .stand) | _ => false))
  fault "pays with an attack that it does not have" (a.pays.any (· matches .force _) && a.source != .field)
  fault "silences its column but never has one" ((a.does.any (· matches .dull _)) && (!r.lanes || c.kind == .unit))
  fault "locks a column by its number" (a.does.any (· matches .lock _ (.column _) _))
  fault "locks a card by its number" (a.does.any (· matches .lock _ (.hollowCard _) _))
  fault "counts targets that nobody chooses" (a.even.isSome && (a.aim matches .none | .every .. | .rest .. | .pair .. | .kept _))
  fault "counts the cards that it pays before it pays them" (a.even.any (fun (x,y) => (x ++ y).contains .paid) && a.moment != .follow)
  fault "names a column, but the rules have none" ((a.aim matches .lane _) && !r.lanes)
  fault "can miss its moment, but it does not start by itself" (a.prompt && !(a.moment matches .when ..))
  fault "names a part of the turn, but the rules have no stages" (!r.stages && a.needs.any (·.stage.isSome))
  -- Costs outside the hand, the field and the grave have no rule.
  fault "has a cost in a wrong zone" ((a.pays ++ c.pays).any fun | .use .vault _ _ => true | _ => false)

/-- The lasting effects of a card work under the rules. -/
private def Card.standingFaults (r : Rules) (c : Card) : Faults := do
  fault "is a secret that nothing can start" (c.stay == .secret && (c.kind != .spell || !r.watch || !c.abilities.any fun a => a.source == .set && (a.moment == .brink || a.moment matches .when ..)))
  fault "doubles texts at a moment that the rules do not double" (c.auras.any fun x => !(x.twice.all fun m => m == .play || m == .enter || m == .leave))
  fault "listens or has a lasting effect, but the rules do not watch" (!r.watch && (!c.auras.isEmpty || c.abilities.any (·.moment matches .when ..)))
  fault "has a lasting effect that the rules do not know" (c.auras.any (fun x => x.bans.any (· matches .card _ | .column _ | .hollowCard _) || (r.mana = 0 && x.cost != 0)))
  fault "has a lasting effect on itself, but it is not on the table" (c.auras.any (fun x => (x.source == .grave || x.source == .hand || x.source == .exile) && x.reach != .all && x.bans.isEmpty && x.cost = 0))
  fault "has a lasting effect beside the table, but the rules are not remote" (!r.remote && c.auras.any (fun x => x.source != .field && x.source != .stand))

/-- The words and the kind of a card fit the rules. -/
private def Card.shapeFaults (r : Rules) (c : Card) : Faults := do
  fault "has a defense, but the rules have no poses" (!r.poses && ((0 < c.defense && !r.lead) || (c.traits.pierce && !r.ranks)))
  fault "has arrows, but the rules have no places" (!c.arrows.isEmpty && r.spots.isEmpty)
  fault "names a rule that the design does not have" (c.recipes.any (·.rule.any (r.customs.size ≤ ·)) || c.auras.any fun x => x.rule.any (r.customs.size ≤ ·) || x.bans.any (fun | .rule k => r.customs.size ≤ k | _ => false) || x.needs.any (·.rule.any (r.customs.size ≤ ·)))
  fault "counts health, but the rules have a clash" (r.clash && c.auras.any (·.filter.wounded.isSome))
  fault "is a weapon or attacks in a rush, but the rules have a clash" ((c.traits.gear || c.traits.rush) && r.clash)
  fault "is a weapon but no plain unit, or units have poses or places" (c.traits.gear && (c.kind != .unit || !c.recipes.isEmpty || r.poses || !r.spots.isEmpty))
  fault "is a unit that stays as a spell" (c.kind == .unit && c.stay != .gone)
  fault "is a ground without a color, with a cost, or in rules that do not use it" (c.ground && (c.kind != .spell || c.yields.isEmpty || !(r.sources || r.lead) || (r.sources && c.stay != .stands) || !c.hues.isEmpty || c.cost != 0))
  -- An answer stops the text that a card has when it comes into play. A card that only stays needs such a text, which can be empty.
  let stops := r.cards.toList.any fun x => x.abilities.any fun a => (match a.moment with | .answer l => l.contains .link | _ => false) && a.does.contains .deny
  fault "comes into play without a text, so no answer can stop it. Give it an ability with the moment `play` and no effect" (r.sources && r.chain && stops && c.kind == .spell && c.stay == .stands && !c.ground && !c.hushed && !c.abilities.any (fun a => a.moment == .play && a.source == .hand))
  fault "gives colors that nobody can use" (!c.yields.isEmpty && !c.ground && !(r.sources && (c.kind == .unit || c.stay != .gone)))
  fault "needs colors that its cost does not hold, or the rules have no sources of mana" (!c.hues.isEmpty && (!r.sources || c.cost < (c.hues.map (·.2)).sum || c.hues.any (·.1 = 0)))

/-- A card grows, retreats and is worn as the rules allow. -/
private def Card.frontFaults (r : Rules) (c : Card) : Faults := do
  fault "changes a retreat or a strike, but the rules have none" (c.auras.any (fun x => x.retreat != 0 || x.fuel != 0) && !r.lead)
  fault "grows from an unknown unit" (c.base.any fun k => c.kind != .unit || !(r.cards[k]?).any (·.kind == .unit))
  fault "needs a front unit, but the rules have none" ((!c.weak.isEmpty || c.retreat != 0) && !r.lead)
  let t := c.traits
  fault "has a word for attacks of several units, but the rules have none" ((t.keen || t.high || t.tall || t.dread || t.watchful || t.meek || t.post) && !r.ranks)
  fault "is worn, but its text does not put it onto a unit" (c.stay == .worn && !(c.at .play).any (fun k => (c.abilities[k]?).any (·.does.contains .wear)) && c.kind == .spell)

/-- The recipes of a card have parts that fit, and an effect uses them. -/
private def Card.recipeFaults (r : Rules) (c : Card) : Faults := do
  for x in c.recipes do
    fault "has a recipe without parts" x.parts.isEmpty
    fault "has a recipe that nothing fits" (x.parts.any (fun p => p.most < p.least) || x.most < x.least)
    fault "has a recipe for a zone in which it never is" ((x.source == .vault) != c.vault && x.source != .grave && x.source != .exile)
    fault "has a recipe that no effect uses" (x.key != 0 && !r.cards.any (·.abilities.any (·.does.any fun | .build k .. => k == x.key | _ => false)))

/-- The abilities that a text starts exist and can follow. -/
private def Card.linkFaults (r : Rules) (c : Card) : Faults := do
  for a in c.abilities do for e in a.does do
    match e with
    | .twist k => fault "changes an effect into an ability that it does not have" ((c.abilities[k]?).all fun x => x.moment != .follow || x.aim != .none)
    | .next k | .wait k _ => fault "goes on with an ability that it does not have" ((c.abilities[k]?).all (·.moment != .follow))
    | .roll l => fault "goes on with an ability that it does not have" (l.isEmpty || l.any (fun k => (c.abilities[k]?).all (·.moment != .follow)))
    | .vow k _ => fault "promises an ability that does not listen" ((c.abilities[k]?).all fun a => !(a.moment matches .when _ false ..))
    | .on i _ => fault "names a target that it does not have" (!(a.aim matches .pair ..) && a.picks.2 ≤ i)
    | .build k .. => fault "builds with a recipe that no card has" (!r.cards.any (·.recipes.any (·.key == k)))
    | _ => pure ()

/-- The rules fit together. -/
private def Rules.tableFaults (r : Rules) : Faults := do
  fault "several units attack at once, but another rule changes fights too" (r.ranks && (r.clash || r.poses || r.beats || r.replay || r.lead))
  fault "mana comes from cards, but another rule gives it too" (r.sources && (0 < r.mana || r.lead))
  fault "units have a front, but another rule does not know it" (r.lead && (r.chain || r.clash || r.poses || 0 < r.mana || !r.spots.isEmpty))
  fault "the rules have prizes but no front unit" (0 < r.prizes && !r.lead)
  fault "cards stay on the table until the chain ends, but the rules have no chain" (r.linger && !r.chain)
  fault "a duel needs two players" (r.players < 2)
  fault "more than two players share places, but `around` does not say where each one sits" (2 < r.players && !r.shared.isEmpty && r.around.isEmpty)
  if !r.around.isEmpty then
    fault "`around` does not have one entry for each player" (r.around.length != r.players)
    let l := ((List.range r.players).flatMap fun s => (List.range r.spots.size).map (r.spot ⟨s⟩)) ++ r.shared.toList
    fault "two places on the table are the same point" (l.eraseDups.length != l.length)
    fault "a player sits at a side of the table, so columns do not meet" (r.lanes && r.around.any (· % 2 = 1))
  fault "partners share their life, but the rules have no teams" (r.bond && r.teams.isEmpty)
  fault "a team has a player who does not sit at the table" (r.players < r.teams.length)
  fault "all players belong to one team" ((let l := (List.range r.players).map (r.teams.getD · 0); l.all fun t => t != 0 && t = l.headD 0))
  fault "partners share their turn, but the rules have no teams" (r.joint && r.teams.all (· = 0))
  fault "both players can answer, but the rules have no chain" (r.both && !r.chain)
  fault "a fight has parts, but the rules have no chain or no clash" (r.beats && !(r.chain && r.clash))
  fault "players choose an order, but no card listens" (r.order && !r.watch)
  fault "the rules have two kinds of phases" (r.stages && r.phases)
  fault "spells and traps have places without a column" (r.lanes && r.spots.size < r.covers)
  fault "one arrival from the hand for each chain, but the rules have no chain or no card listens" (r.solo && !(r.chain && r.watch))
  fault "a hand never has more cards than a player can keep" (r.keep.any (r.full < ·))
  fault "the number of places is not the number of units" (!r.spots.isEmpty && r.spots.size != r.slots)
  fault "the gift is an unknown card" (r.gift.any (r.cards.size ≤ ·))
  fault "the rules have traps but no chain" (!r.chain && r.cards.any (·.kind == .trap))
  let names := r.cards.toList.map (·.name)
  for x in names.eraseDups do fault s!"the name '{x}' is repeated" (1 < names.count x)

/-- All faults of a card. -/
private def Card.faults (r : Rules) (c : Card) : Faults := do
  c.playFaults r
  for a in c.abilities do
    a.aimFaults c
    a.supplyFaults r
    a.moveFaults r c
    a.timingFaults r c
    a.choiceFaults r c
    a.costFaults r c
  c.standingFaults r
  c.shapeFaults r
  c.frontFaults r
  c.recipeFaults r
  c.linkFaults r

/-- Faults of the tables: a missing card, an effect without a target, a target without an effect, a card that nobody can ever play, two texts for the play of one card and answers in rules without a
chain. -/
def Rules.issues (r : Rules) : List String :=
  let cards := r.cards.toList.flatMap fun c => ((c.faults r).run #[]).2.toList.map (s!"'{c.name}' {·}")
  (cards ++ ((r.tableFaults).run #[]).2.toList).eraseDups

/-! ## Duels by chance -/

/-- Go on with random legal moves until the duel ends or `most` moves are over. `good` looks at each state. The answer holds the last state, and whether the duel ended, each state was good and no turn
was endless. It is a test of the rules, not of players. -/
def wander (r : Rules) (d : CardDuel) (seed : Nat) (good : CardDuel → Bool := fun _ => true) (most : Nat := 4000) : CardDuel × Bool := Id.run do
  let mut d := d
  let mut dice := Lab.Dice.ofSeed seed
  for _ in [0:most] do
    if d.over then break
    let l := d.legal r
    let (k,next) := dice.roll l.length
    dice := next
    d := d.step r (l.getD k .pass)
    if d.endless || !good d then return (d,false)
  return (d,d.over)

/-! ## Moves of one turn as flows of resources -/

namespace Resource
/-- Numbers of the common resources. Each ability that starts by itself has one more resource, which counts how often it waits. Each vault card has one too. -/
def iMana := 0
def iHand := 1
def iField := 2
def iGrave := 3
def iReady := 4
def iSummons := 5
def iBase := 6
end Resource

/-- Amounts of resources, as `TurnFlow` reads them. -/
private abbrev Amounts := List (Nat × Nat)

/-- The cards that count for the flows of one turn, with the resources that belong to them. -/
private structure Ledger where
  rules : Rules
  known : List (Nat × Card)
  /-- The card, the ability and the moment of each effect that starts by itself, with a position that gives its resource. -/
  waits : List ((Nat × Nat × Moment) × Nat)
  /-- The resource of each vault card. -/
  vault : List (Nat × Nat)

/-- The given cards and the cards that their effects make. -/
private def Ledger.of (r : Rules) (cards : List Nat) : Ledger :=
  let made (c : Nat) : List Nat := ((r.cards[c]?).elim [] (·.abilities)).flatMap fun a => a.does.filterMap fun | .make k _ | .give k _ => some k | _ => none
  let known := (cards ++ cards.flatMap made).eraseDups.filterMap fun n => (r.cards[n]?).map (n,·)
  let waits := (known.flatMap fun (n,c) => c.abilities.zipIdx.filterMap fun (a,k) => match a.moment with | .play | .act | .answer _ | .when .. | .instead .. | .follow => none | m => some (n,k,m)).zipIdx
  {rules := r,known,waits,vault := (known.filter (·.2.vault)).zipIdx.map fun ((n,_),i) => (n,Resource.iBase+waits.length+i)}

namespace Ledger
open Resource
variable (l : Ledger)

private def size : Nat := iBase+l.waits.length+l.vault.length
/-- Each effect whose card and moment fit waits `count` times. -/
private def token (ok : Nat → Moment → Bool) (count : Nat) : Amounts := l.waits.filterMap fun ((n,_,m),i) => if ok n m then some (iBase+i,count) else none
/-- What the arrival of a card starts. -/
private def comes (n count : Nat) : Amounts := l.token (fun c m => m == .enter && c = n) count ++ l.token (fun _ m => m == .ally) (count*l.rules.slots)
/-- What the fall of units starts. Any unit that fits can fall. -/
private def falls (f : Filter) (count : Nat) : Amounts :=
  l.token (fun c m => m == .leave && ({f with weak := none} : Filter).card l.rules c) count ++ l.token (fun _ m => m == .fall) (count*l.rules.slots)
/-- Only a swift unit can attack in the turn in which it arrives. -/
private def quick (n : Nat) : Bool := (l.rules.cards[n]?).any (·.traits.swift)
private def lands (n : Nat) : Amounts := [(iField,1)] ++ (if l.quick n then [(iReady,1)] else []) ++ l.comes n 1

/-- What the costs of card `n` take and give. -/
private def pays (costs : List Pay) (from_ : Zone) (n : Nat) : Amounts × Amounts := costs.foldl (init := ([],[])) fun (t,g) p => match p with
  | .mana k => ((iMana,k) :: t,g) | .life _ => (t,g)
  | .use .field k f => ((iField,k) :: t,(iGrave,k) :: l.falls f k ++ g)
  | .use .hand k _ => ((iHand,k) :: t,(iGrave,k) :: g)
  | .use .grave k _ => ((iGrave,k) :: t,g)
  | .use _ k _ => (t,(iGrave,k) :: g)
  | .total .. | .summon | .banish .. | .detach _ | .unmark .. | .half | .top .. | .show .. | .deck .. | .prey .. | .many .. | .vanish .. | .force _ | .lot .. | .spend .. | .rule _ | .tap | .tint .. | .surge .. | .unload .. | .wound _ => (t,g)
  | .self => match from_ with
    | .field => ((iField,1) :: t,(iGrave,1) :: l.falls {only := some n} 1 ++ g)
    | .hand => ((iHand,1) :: t,(iGrave,1) :: g)
    | .grave => ((iGrave,1) :: t,g)
    | _ => (t,g)

/-- What the effects of an ability of the player take and give, without the card that `call`, `take` or `bury` moves. A step for each
opponent counts once for each of them. -/
private def effects (n : Nat) (a : Ability) : Amounts × Amounts := (a.does.flatMap fun | .each e => List.replicate (l.rules.players-1) e | e => [e]).foldl (init := ([],[])) fun (t,g) e => match e with
  | .draw k | .give _ k => (t,(iHand,k) :: g)
  | .mana k => (t,(iMana,k) :: g)
  | .summons k => (t,(iSummons,k) :: g)
  | .make c k => (t,(iField,k) :: (if l.quick c then [(iReady,k)] else []) ++ l.comes c k ++ g)
  | .grow _ _ x => (t,if x.swift then (iReady,1) :: g else g)
  | .hurt _ | .destroy => (t,if (a.aim matches .unit .foe _) || (a.aim matches .any .foe) then g else (iGrave,1) :: l.falls {} 1 ++ g)
  | .hurtAll w _ | .destroyAll w => (t,if w == .foe then g else (iGrave,l.rules.slots) :: l.falls {} l.rules.slots ++ g)
  | .bounce => (t,(iHand,1) :: l.vault.map (fun x => (x.2,1)) ++ g)
  | .arrive => match a.source with
    | .hand => ((iHand,1) :: t,l.lands n ++ g) | .grave => ((iGrave,1) :: t,l.lands n ++ g)
    | .vault => ((l.vault.lookup n).elim t (fun i => (i,1) :: t),l.lands n ++ g) | _ => (t,g)
  | _ => (t,g)

/-- What an ability takes and gives, once for each card that it can move, with the name of this card. -/
private def texts (n : Nat) (a : Ability) : List (String × Amounts × Amounts) :=
  let common := l.effects n a
  let moves := a.does.filterMap fun | .call => some 0 | .take => some 1 | .bury => some 2 | _ => none
  match moves.head?,a.aim with
  | some m,.card z f _ => (l.known.filter fun (c,_) => f.card l.rules c).map fun (c,x) =>
      let from_ := match z with | .hand => [(iHand,1)] | .grave => [(iGrave,1)] | .vault => (l.vault.lookup c).elim [] fun i => [(i,1)] | _ => []
      let to_ := match m with | 0 => l.lands c | 1 => [(iHand,1)] | _ => [(iGrave,1)]
      (" with " ++ x.name,from_ ++ common.1,to_ ++ common.2)
  | _,_ => [("",common.1,common.2)]

/-- The plays of a card from the hand. -/
private def fromHand (n : Nat) (c : Card) : List TurnFlow :=
  if c.kind == .trap then [{name := c.name ++ " set",takes := [(iHand,1)]}] else
  if !c.plain || c.vault then [] else
  let r := l.rules
  let base_ := l.pays c.pays .hand n
  let summon := if c.kind == .unit && 0 < r.summons then [(iSummons,1)] else []
  let after := if c.kind == .unit then l.lands n else (iGrave,1) :: l.token (fun _ m => m == .cast) r.slots
  let takes := (iHand,1) :: (if 0 < r.mana then [(iMana,c.cost)] else []) ++ summon ++ base_.1
  (if c.kind == .unit then [{name := c.name,takes,gives := after ++ base_.2}] else []) ++
  (c.abilities.filter (·.moment == .play)).flatMap fun a =>
    let p := l.pays a.pays .hand n
    (l.texts n a).map fun (what,t,g) => {name := c.name ++ what,takes := takes ++ p.1 ++ t,gives := after ++ base_.2 ++ p.2 ++ g,limit := if a.once then some 1 else none}

/-- The other uses of a card: abilities that the player uses, that answer or that start by themselves. -/
private def abilities (n : Nat) (c : Card) : List TurnFlow :=
  c.abilities.zipIdx.flatMap fun (a,k) =>
    let p := l.pays a.pays a.source n
    let wait := match l.waits.find? (fun x => x.1.1 = n && x.1.2.1 = k) with | some (_,i) => [(iBase+i,1)] | none => []
    match a.moment with
    | .play => []
    -- An own answer needs an answer of the other player before it.
    | .answer _ => (l.texts n a).map fun (what,t,g) =>
        {name := c.name ++ " answers" ++ what,takes := p.1 ++ t,gives := (iGrave,1) :: p.2 ++ g,limit := some (if a.once then 1 else (l.rules.players-1)*(l.rules.covers+l.rules.full))}
    | _ => (l.texts n a).map fun (what,t,g) =>
        {name := c.name ++ (if a.moment == .act then " used" else " waits") ++ what,takes := wait ++ p.1 ++ t,gives := p.2 ++ g,limit := if a.once then some 1 else none}

/-- Attacks, and the answers of the other player. Each answer uses one cover or one card of the hand of an opponent. The worst answer removes all units. -/
private def fights : List TurnFlow :=
  let r := l.rules
  [{name := "attack",takes := [(iReady,1)]},{name := "attack and fall",takes := [(iReady,1),(iField,1)],gives := (iGrave,1) :: l.falls {} 1}] ++
  if r.chain then [{name := "answer",gives := (iGrave,r.slots) :: (iHand,1) :: l.vault.map (fun x => (x.2,1)) ++ l.falls {} r.slots,limit := some ((r.players-1)*(r.covers+r.full))}] else []
end Ledger

open Resource in
/-- The moves of the player whose turn it is, as flows between resources. The numbers of a flow err to the safe side: it takes at least and gives at most what the engine does. Moves that attack, moves
that let own units fall and the answers of the other player are in the list. `cards` are all cards that the player can meet in this turn. The answer holds the number of resources, the pool at the
start of a turn with full zones, and the flows. -/
def Rules.flows (r : Rules) (cards : List Nat) : Nat × List (Nat × Nat) × Array TurnFlow :=
  let l := Ledger.of r cards
  let start := [(iMana,r.mana+r.early),(iHand,r.full+1),(iField,r.slots),(iReady,r.slots),(iSummons,r.summons)] ++ l.token (fun _ m => m == .dawn || m == .dusk) r.slots ++
    l.vault.map fun (n,i) => (i,(r.cards[n]?).elim 0 (·.copies))
  (l.size,start,((l.known.flatMap fun (n,c) => l.fromHand n c ++ l.abilities n c) ++ l.fights).toArray)

/-- The most moves and waiting effects of one turn, for these cards and at most `grave` cards in the grave at its start. The proof of `TurnFlow.most_sound` covers each order of these flows. The
answer is `none` if the search finds no weights, if `uncharted` names a card, or if the rules have `poses`, `both`, `stages`, `beats`,
`replay`, `sources`, `ranks` or `lead`. At a table of more than two, the turns to another opponent count too. -/
def Rules.turnLimit? (r : Rules) (cards : List Nat) (grave : Nat := 0) : Option Nat :=
  if r.sources || r.ranks || r.lead || r.poses || r.both || r.stages || r.beats || r.replay || r.uncharted.any fun n => cards.contains (r.find n) then none else
  let (size,start,all) := r.flows cards
  -- Partners who share a turn have a pool of their own each. All pools together count as one.
  let crew := if r.joint then (r.teams.map fun t => r.teams.count t).foldl max 1 else 1
  let start := ((Resource.iGrave,grave) :: start).map fun (k,n) => (k,crew*n)
  let all := if crew = 1 then all else all.map fun t => {t with limit := t.limit.map (crew*·)}
  -- At a larger table each of them can turn to another opponent and give the word away before each move, and once more at the end.
  let turns := if r.players ≤ 2 then 0 else if crew = 1 then 1 else 2*crew
  (TurnFlow.bound? size start all).map fun n => (turns+1)*n+turns

/-- A small set of moves that can feed each other. The list is empty if one turn has a limit. It does not see what the cards of `uncharted` do. -/
def Rules.loops (r : Rules) (cards : List Nat) : List String := let (size,_,all) := r.flows cards; TurnFlow.suspects size all

/-- What a player can see of a state, without the counters and the record of the duel. -/
private def bare (d : CardDuel) : CardDuel :=
  let of_ (p : Seat) : Seat := {p with cast := 0}
  {d with moves := 0,late := false,tick := 0,passes := 0,came := [],news := 0,heard := [],log := [],chances := 0,answers := 0,fresh := 0,a := of_ d.a,b := of_ d.b,more := d.more.map of_}

/-- Faults of one state of a duel: no legal move, one move two times in the list, two things on the table with one number, two units of a player in one place, a player who is out and still decides or still
has cards, and a legal move that changes nothing. Call it for
the states of many duels. It finds faults of the engine and of `Rules.customs`, and an empty list proves nothing about other states. -/
def faults (r : Rules) (d : CardDuel) : List String :=
  if d.over then [] else
  let l := d.legal r
  let ids := d.fields.map (·.id) ++ d.allCovers.map (·.id)
  let places (p : Seat) : List Nat := (p.field.filter (!·.traits.gear)).map (·.place)
  let twice {α : Type} [BEq α] (l : List α) : Bool := l.eraseDups.length != l.length
  let was := bare d
  -- A choice that an effect asks for can have an answer without a change.
  let idle := if d.choosing then [] else l.filter fun m => m != .pass && bare (d.step r m) == was
  (if l.isEmpty then ["no legal move"] else []) ++ (if twice l then ["one move two times"] else []) ++ (if twice ids then ["two things with one number"] else []) ++
    (if (d.seat d.turnOf).out then ["a player who is out decides"] else []) ++
    (if d.anySeat fun p => p.out && !(p.field.isEmpty && p.covers.isEmpty && p.hand.isEmpty && p.deck.isEmpty) then ["a player who is out has cards"] else []) ++
    (if d.sides.any fun s => (d.seat s).field.any (fun b => (d.seat (d.owner s b)).out) || (d.seat s).covers.any fun c => (d.seat (d.past s c.stolen)).out then ["a card belongs to a player who is out"] else []) ++
    (if !r.spots.isEmpty && d.anySeat (twice <| places ·) then ["two units in one place"] else []) ++ idle.map fun m => s!"a move without a change: {reprStr m}"

end Gamelib.CardDuel
