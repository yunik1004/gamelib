import Gamelib.World.Rules.TurnsSkill
import Gamelib.World.Rules.TurnsState

/-! The text of a skill, a state or a reaction in words, written from its data. The rule reads the same data, so the text on a card and the rule cannot differ. Each field that changes what happens
comes into the text. Numbers have at most six places after the point.

Limits: the sentences are plain English and not short. A part that the caller writes as a function (`Act.run`) has no words, and `Skill.unwritten` finds it. Words of a design, such as the name of a
meter, go through `say`, so a game can put its own words in. -/

namespace Gamelib.World.Rules.Turns
open Blockout (Vec)
namespace Text

private def num (x : Float) : String := if x == x.floor && x.abs < 1e15 then toString x.toInt64.toInt else
  let s := (toString x).dropEndWhile (· == '0'); s.toString
private def vec (v : Vec) : String := s!"{num v.x}/{num v.y}/{num v.z}"
private def joined (l : List String) (sep : String := ", ") : String := sep.intercalate (l.filter (· != ""))

/-- A thing of a text in words. -/
def Who.write : Who → String
  | .user => "you" | .this => "this card" | .target => "the target" | .it => "it"
  | .cause => "the one who did it" | .whom => "the one to whom it was done" | .answer => "the first chosen thing"
  | .chosen k => s!"target {k+1}"
  | .owner x => s!"the owner of {x.write}"
  | .head x => s!"the side of {x.write}"
  | .scene x => s!"the table of {x.write}"
  | .tied x a => s!"the {a} of {x.write}"
  | .named n => s!"'{n}'"

section
variable (say : String → String)
mutual
/-- A number in words. -/
def Num.write : Num → String
  | .lit x => num x
  | .given => "X"
  | .word => "the number of the chosen word"
  | .stat x n o => s!"the {say n} of {x.write}" ++ if o == 0 then "" else s!" (or {num o})"
  | .base x n o => s!"the lasting {say n} of {x.write}" ++ if o == 0 then "" else s!" (or {num o})"
  | .level x m => s!"how much {say m} {x.write} has left"
  | .most x m => s!"the greatest {say m} of {x.write}"
  | .goods x g => s!"the number of {say g} that {x.write} holds"
  | .tie x y a => s!"the tie {say a} from {x.write} to {y.write}"
  | .takes x k => s!"the weakness of {x.write} against {if k == "" then "any harm" else say k}"
  | .into x a t => s!"the number of things with {say a} to {x.write} for which {t.write}"
  | .far x y => s!"the meters between {x.write} and {y.write}"
  | .cover x y => s!"the hidden part of {y.write} as seen by {x.write}"
  | .count t => s!"the number of things for which {t.write}"
  | .sum t n => s!"the sum of ({n.write}) over all things for which {t.write}"
  | .die s => s!"a die with {s} sides"
  | .pool n p => s!"the good ones of ({n.write}) dice with the chance {p.write}"
  | .among l => s!"one by chance of ({Num.writeAll l})"
  | .names t => s!"the number of different names of things for which {t.write}"
  | .pick t a b => s!"({a.write} if {t.write}, else {b.write})"
  | .add a b => s!"({a.write} + {b.write})"
  | .sub (.lit 0) b => s!"-{b.write}"
  | .sub a b => s!"({a.write} - {b.write})"
  | .mul a b => s!"({a.write} times {b.write})"
  | .div a b => s!"({a.write} divided by {b.write})"
  | .min a b => s!"the smaller one of ({a.write}) and ({b.write})"
  | .max a b => s!"the greater one of ({a.write}) and ({b.write})"
  | .floor a => s!"({a.write}), rounded down"
/-- Numbers in words. -/
def Num.writeAll : List Num → String
  | [] => ""
  | [a] => a.write
  | a :: l => a.write ++ ", " ++ Num.writeAll l
/-- A condition in words. -/
def Test.write : Test → String
  | .yes => "anything holds"
  | .le a b => s!"{a.write} is at most {b.write}"
  | .same x y => s!"{x.write} is the same as {y.write}"
  | .foe x y => s!"{y.write} is an enemy of {x.write}"
  | .friend x y => s!"{y.write} is on the side of {x.write}"
  | .kind x k => s!"{x.write} is of the kind {say k}"
  | .name x n => s!"{x.write} has the name '{n}'"
  | .side x s => s!"{x.write} belongs to the side '{s}'"
  | .fact x k v => s!"{say k} of {x.write} is '{v}'"
  | .zone x z => s!"{x.write} lies in the {say z}"
  | .here x => s!"{x.write} is in play"
  | .body x => s!"{x.write} has a body"
  | .sees x y => s!"{x.write} sees {y.write}"
  | .seated x y => s!"{x.write} and {y.write} sit at one table"
  | .says s => s!"it was about '{s}'"
  | .paid x => s!"{x.write} went for the cost"
  | .picked x => s!"{x.write} is a target"
  | .answered x => s!"{x.write} was chosen"
  | .and a b => s!"({a.write} and {b.write})"
  | .or a b => s!"({a.write} or {b.write})"
  | .not a => s!"not ({a.write})"
end

/-- A group in words. -/
def Group.write : Group → String
  | .one x => x.write
  | .targets => "all targets"
  | .paid => "all that went for the cost"
  | .answers => "all chosen things"
  | .all t => s!"everything for which {t.write say}"
  | .some_ n t => s!"{n.write say} by chance of the things for which {t.write say}"
  | .best n b t => s!"{n.write say} with the greatest ({b.write say}) of the things for which {t.write say}"
  | .lots n b t => s!"{n.write say} by chance, weighted by ({b.write say}), of the things for which {t.write say}"

private def maybe (b : Bool) (s : String) : String := if b then s else ""
private def what (t : Thing) : String :=
  let list (l : List (String × Float)) := joined (l.map fun (k,x) => s!"{say k} {num x}")
  joined [s!"'{t.name}'",maybe (t.kind != "") s!"of the kind {say t.kind}",maybe (t.side != "") s!"for '{t.side}'",list t.stats,
    joined (t.meters.map fun (k,m) => s!"{say k} {num m.value} from {num m.least} to {num m.most}"),joined (t.goods.map fun (k,n) => s!"{n} {say k}"),
    joined (t.facts.map fun (k,v) => s!"{say k} '{v}'"),maybe (!t.parts.isEmpty) s!"with a body of {num t.mass} kilograms"]

mutual
/-- One act in words. -/
def Act.write : Act → String
  | .hit g n k knock lift spare breaks round => joined ([s!"{g.write say} takes {n.write say} {if k == "" then "harm" else say k}",maybe (knock != 0) s!"is thrown back at {num knock} m/s",
      maybe (lift != 0) s!"is thrown up at {num lift} m/s",maybe spare "keeps at least one point",maybe breaks "no guard helps",maybe round "from all sides"])
  | .split g n k r => s!"{n.write say} {if k == "" then "harm" else say k} is shared in order among {g.write say}" ++ (r.elim "" fun r => s!", and the rest goes to {r.write}")
  | .fill g m n => s!"{say m} of {g.write say} changes by {n.write say}"
  | .give g m n most least => s!"{g.write say} gets {n.write say} {say m}" ++ maybe (most != 99) s!", at most {num most}" ++ maybe (least != 0) s!", at least {num least}"
  | .cure g m => s!"{g.write say} loses all {say m}"
  | .learn g k v => s!"{say k} of {g.write say} is now '{v}'"
  | .stat g s n => s!"{say s} of {g.write say} is {n.write say} for good"
  | .limit g m a b => s!"{say m} of {g.write say} has new ends" ++ (a.elim "" fun a => s!", at least {a.write say}") ++ (b.elim "" fun b => s!", at most {b.write say}")
  | .cool g n s => s!"{g.write say} cannot use {if s == "" then "the last skill" else s!"'{s}'"} again for {n.write say}"
  | .become g x keep body => s!"{g.write say} becomes like {x.write}" ++ maybe body " with its body" ++ maybe (!keep.isEmpty) s!", but keeps {joined (keep.map say)}"
  | .revert g => s!"{g.write say} is itself again"
  | .evolve g t => s!"{g.write say} turns for good into {what say t}"
  | .mark g s a b => s!"{say s} of {g.write say} counts {a.write say} times plus {b.write say} for a moment"
  | .deal a b g n => s!"{n.write say} {say g} go from {a.elim "the stock" Who.write} to {b.elim "the stock" Who.write}"
  | .tie g x a n => s!"the tie {say a} from {g.write say} to {x.write} changes by {n.write say}"
  | .move g z top o => s!"put {g.write say} {if top then "on top of" else "under"} the {say z}" ++ o.elim "" fun o => s!", open for '{o}'"
  | .show_ g x => s!"{x.write} sees {g.write say}"
  | .draw x n a b r => s!"{x.write} moves {n.write say} cards from the {say a} to the {say b}" ++ r.elim "" fun r => s!", and the {say r} is shuffled when it runs out"
  | .shuffle x z => s!"shuffle the {say z} of {x.write}"
  | .turnUp x n t a b c => s!"turn up cards of the {say c} of {x.write} into the {say a} until there are {n.write say}, or one of them fits: {t.write say}. Then all go to the {say b}"
  | .spawn t x o n => s!"{n.write say} new {what say t} come beside {x.write} at {vec o}"
  | .copy g x z => s!"{x.write} gets copies of {g.write say} in the {say z}"
  | .remove g => s!"{g.write say} leaves the game"
  | .destroy g => s!"destroy {g.write say}"
  | .seize g x => s!"{x.write} takes control of {g.write say}"
  | .release g => s!"{g.write say} goes back to the first owner"
  | .leap g x o => s!"{g.write say} moves at once to {x.elim "the aimed place" Who.write} at {vec o}"
  | .shove g n l => s!"{g.write say} is pushed away at {n.write say} m/s" ++ maybe (l != 0) s!" and up at {num l} m/s"
  | .order g v x s => s!"{g.write say} must {say v}" ++ (x.elim "" fun x => s!" at {x.write}") ++ maybe (s != "") s!" with '{s}'"
  | .use x s g n c => s!"{x.write} uses '{s}' of {c.write} for free" ++ (g.elim "" fun g => s!" on {g.write say}") ++ s!" with X = {n.write say}"
  | .queue x s g n c => s!"'{s}' of {c.write} waits in line for {x.write}" ++ (g.elim "" fun g => s!" on {g.write say}") ++ s!" with X = {n.write say}"
  | .event k a b n s => s!"tell '{k}'" ++ (a.elim "" fun a => s!" from {a.write}") ++ (b.elim "" fun b => s!" to {b.write}") ++ s!" with {n.write say}" ++ maybe (s != "") s!" about '{s}'"
  | .area a x s => s!"'{a.name}' of the kind {say a.kind} fills {vec a.size} meters at {x.elim "the aimed place" Who.write} and {vec a.at_} for {num s} seconds" ++
      maybe (a.density != 0) s!", density {num a.density}" ++ maybe (a.drag != 0) s!", drag {num a.drag}" ++ maybe (a.flow.length != 0) s!", flow {vec a.flow}"
  | .ask g => s!"{g.write say} can answer"
  | .deny g => s!"{g.write say} does nothing"
  | .retarget g h => s!"{g.write say} now aims at {h.write say}"
  | .hurry g f => s!"{g.write say} comes {if f then "next" else "last"} in the order of turns"
  | .again g => s!"{g.write say} has one more turn"
  | .mimic x y g => s!"{x.write} does the last skill of {y.write}" ++ g.elim "" fun g => s!" on {g.write say}"
  | .roll p a b => s!"with the chance {p.write say}: [{writes a}], else: [{writes b}]"
  | .if_ t a b => s!"if {t.write say}: [{writes a}], else: [{writes b}]"
  | .each g l => s!"for each of {g.write say} as the target: [{writes l}]"
  | .times n l => s!"{n.write say} times: [{writes l}]"
  | .later s l => s!"after {num s} seconds: [{writes l}]"
  | .run _ => "something without words happens"
/-- Some acts in words. -/
def writes : List Act → String
  | [] => "nothing"
  | [a] => a.write
  | a :: l => a.write ++ "; " ++ writes l
end

/-- A cost in words. -/
def Cost.write : Cost → String
  | .meter x m n => s!"{n.write say} {say m} of {x.write}"
  | .goods x g n => s!"{n.write say} {say g} from {x.write}"
  | .cards t a b z s lot => s!"{if a == b then toString a else s!"{a} to {b}"} things{if lot then " by chance" else ""} into the {say z} for which {t.write say}" ++
      s.elim "" fun (n,a,b) => s!", and the sum of ({n.write say}) is {num a} to {num b}"
/-- A question in words. -/
def Ask.write (a : Ask) : String :=
  s!"{a.who.write} chooses" ++ (a.fits.elim "" fun t => s!" {a.count.1.write say} to {a.count.2.write say} things for which {t.write say}") ++
  maybe (!a.words.isEmpty) s!" one of: {joined (a.words.map fun w => s!"'{w}'")}" ++ maybe a.sorts " and puts them in order" ++ maybe (0 < a.within) s!" within {num a.within} seconds"
end
end Text
open Text

/-- The text of a skill. `say` gives the words of the game for meters, zones and other names. -/
def Skill.write (s : Skill) (say : String → String := id) : String :=
  let test (t : Test) : Bool := match t with | .yes => false | _ => true
  let steps := s.steps.zipIdx.flatMap fun (l,k) =>
    (s.parts.filter (·.1 == k)).take 1 |>.map (fun (_,p) => s!"Now is '{p}', and everybody can answer.") |>.append
    (((s.asks.filter (·.1 == k)).take 1).map fun (_,a) => a.write say ++ ".") |>.append (if l.isEmpty then [] else [s!"{writes say l}."])
  " ".intercalate <| (([s!"{s.name}.",
    joined (s.tags ++ (if s.open_ then ["others can answer"] else []) ++ (if 0 < s.fast then [s!"answer of speed {s.fast}"] else []) ++ (if s.hush then ["nobody can answer"] else []) ++
      (if s.free then ["at any time"] else []) ++ (if s.learned then ["must be learned"] else [])),
    if test s.needs then s!"Only if {s.needs.write say}." else "",
    (s.card.elim "" fun t => s!"Played with a card for which {t.write say}."),
    if s.costs.isEmpty then "" else s!"Costs {joined (s.costs.map (Cost.write say)) " and "}.",
    (s.target.elim "" fun t => s!"Targets {s.targets.1} to {s.targets.2} things for which {t.write say}" ++ (if s.reach < 1e8 then s!", within {num s.reach} meters" else "") ++
      (if s.sight then ", in sight" else "") ++ "."),
    if 0 < s.windup then s!"Takes {num s.windup} seconds." else ""] ++ steps ++
   [if 0 < s.cool then s!"Then wait for {num s.cool} {if s.cools == "" then "seconds" else s!"times '{s.cools}'"}." else "",
    if s.into == "" then "" else s!"The card goes to the {say s.into}."]).filter (· != ""))

/-- The text of a state. -/
def State.write (s : State) (say : String → String := id) : String :=
  " ".intercalate <| ([s!"{s.name}.",joined s.tags,joined (s.stats.map fun (k,a,b) => s!"{say k} counts {a.write say} times plus {b.write say}") "; ",
    if s.on == "" then "It stays." else s!"At each '{s.on}' it falls by {s.falls.write say}" ++ (if s.pulse.isEmpty then "." else s!", and: {writes say s.pulse}."),
    if s.ends.isEmpty then "" else s!"At the end: {writes say s.ends}.",if s.group == "" then "" else s!"Only the strongest of the group '{s.group}' works.",
    if s.bound then "It ends when its giver is gone." else ""]).filter (· != "")

/-- The text of a reaction. -/
def Reaction.write (r : Reaction) (say : String → String := id) : String :=
  let test (t : Test) : Bool := match t with | .yes => false | _ => true
  (if r.name == "" then "" else s!"{r.name}. ") ++ s!"When '{r.on}' happens " ++ (match r.role with | .who => "by it" | .whom => "to it" | .any => "anywhere") ++
  (if test r.bearer then s!", for each thing for which {r.bearer.write say}" else "") ++ (if test r.if_ then s!", if {r.if_.write say}" else "") ++ s!": {writes say r.does}." ++
  if r.firm then " Nothing blanks it." else ""

/-- Skills with a part that has no words, because the caller wrote it as a function. -/
def Skill.unwritten (l : List Skill) : List String := (l.filter fun s => (s.steps.flatMap Act.flats).any fun | .run _ => true | _ => false).map (·.name)

end Gamelib.World.Rules.Turns
