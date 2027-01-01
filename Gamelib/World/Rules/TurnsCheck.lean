import Gamelib.World.Rules.TurnsSkill
import Gamelib.World.Rules.TurnsState

/-! Checks of skills, states, reactions and cards as data, without a run of the game. `Content.faults` finds unknown names, `Content.unusable` finds skills and cards that nobody can ever use, and
`Content.loops` finds reactions that can start each other without an end. `deckFaults` holds a deck against the limits of a design.

Limits: a part that the caller writes as a function (`Act.run`) is not read. A loop in the list can still end, for example because a target dies, so look at it. A word that only another rule knows
belongs into `Content.words`. What the players of real runs never use is the business of the checks in `World.Check`. -/

namespace Gamelib.World.Rules.Turns
open Text

/-- All parts of a design that are texts, and the things that it starts with. `words` are names that other rules use, so nobody reports them. -/
structure Content where
  skills : List Skill := []
  states : List State := []
  reactions : List Reaction := []
  things : List Thing := []
  words : List String := []
  deriving Inhabited

namespace Text

/-- A word in a text and what it stands for: `name`, `kind`, `zone`, `stat`, `meter`, `good`, `says` or `skill`. A leading `>` marks a word that the text makes or gives, and not only reads. -/
abbrev Word := String × String

mutual
/-- The words of a number. -/
def Num.words : Num → List Word
  | .stat _ n _ | .base _ n _ => [("stat",n)]
  | .level _ m | .most _ m => [("meter",m)]
  | .goods _ g => [("good",g)]
  | .into _ _ t | .count t | .names t => t.words
  | .sum t n => t.words ++ n.words
  | .pool a b | .add a b | .sub a b | .mul a b | .div a b | .min a b | .max a b => a.words ++ b.words
  | .pick t a b => t.words ++ a.words ++ b.words
  | .floor a => a.words
  | .among l => Num.allWords l
  | .takes _ k => [("hit",k)]
  | _ => []
/-- The words of some numbers. -/
def Num.allWords : List Num → List Word
  | [] => []
  | a :: l => a.words ++ Num.allWords l
/-- The words of a condition. -/
def Test.words : Test → List Word
  | .le a b => a.words ++ b.words
  | .kind _ k => [("kind",k)]
  | .name _ n => [("name",n)]
  | .zone _ z => [("zone",z)]
  | .says s => [("says",s)]
  | .and a b | .or a b => a.words ++ b.words
  | .not a => a.words
  | _ => []
end

/-- The words of a group. -/
def Group.words : Group → List Word
  | .all t => t.words
  | .some_ n t => n.words ++ t.words
  | .best n m t | .lots n m t => n.words ++ m.words ++ t.words
  | .one (.named n) => [("name",n)]
  | _ => []

/-- The words of one act without the acts inside of it, see `Act.flats`. -/
def Act.words : Act → List Word
  | .hit g n k .. => g.words ++ n.words ++ (if k == "" then [] else [(">hit",k)])
  | .fill g m n => ("meter",m) :: g.words ++ n.words
  | .give g m n _ _ => (">meter",m) :: g.words ++ n.words
  | .cure g m => ("meter",m) :: g.words
  | .learn g k v => (if k == "zone" then [(">zone",v)] else []) ++ g.words
  | .stat g s n => (">stat",s) :: g.words ++ n.words
  | .mark g s a b => (">stat",s) :: g.words ++ a.words ++ b.words
  | .limit g m a b => ("meter",m) :: g.words ++ (a.elim [] Num.words) ++ b.elim [] Num.words
  | .cool g n s => (if s == "" then [] else [("skill",s)]) ++ g.words ++ n.words
  | .deal _ _ g n => (">good",g) :: n.words
  | .move g z .. => (">zone",z) :: g.words
  | .draw _ n a b r => [("zone",a),(">zone",b)] ++ (r.elim [] fun z => [("zone",z)]) ++ n.words
  | .shuffle _ z => [("zone",z)]
  | .turnUp _ n t a b c => [(">zone",a),(">zone",b),("zone",c)] ++ n.words ++ t.words
  | .spawn t _ _ n => (">name",t.name) :: (">kind",t.kind) :: (t.meters.map fun m => (">meter",m.1)) ++ (t.stats.map fun m => (">stat",m.1)) ++ [(">zone",zoneOf t)] ++ n.words
  | .evolve g t => (">name",t.name) :: (t.meters.map fun m => (">meter",m.1)) ++ (t.stats.map fun m => (">stat",m.1)) ++ g.words
  | .copy g _ z => (">zone",z) :: g.words
  | .destroy g => (">zone","grave") :: g.words
  | .use _ s g n _ | .queue _ s g n _ => ("skill",s) :: (g.elim [] Group.words) ++ n.words
  | .tie g _ _ n | .shove g n _ => g.words ++ n.words
  | .roll n _ _ | .times n _ => n.words
  | .if_ t _ _ => t.words
  | .retarget a b => a.words ++ b.words
  | .split g n k _ => g.words ++ n.words ++ (if k == "" then [] else [(">hit",k)])
  | .show_ g _ | .remove g | .seize g _ | .release g | .leap g .. | .order g .. | .ask g | .deny g | .hurry g _ | .again g | .each g _ | .become g .. | .revert g => g.words
  | _ => []
/-- The words of a cost. -/
def Cost.words : Cost → List Word
  | .meter _ m n => ("meter",m) :: n.words
  | .goods _ g n => ("good",g) :: n.words
  | .cards t _ _ z s _ => (">zone",z) :: t.words ++ s.elim [] (·.1.words)

end Text

/-- All words of a skill. -/
def Skill.words (s : Skill) : List Word :=
  (s.steps.flatMap Act.flats).flatMap Act.words ++ s.needs.words ++ s.card.elim [] Test.words ++ s.target.elim [] Test.words ++ s.costs.flatMap Cost.words ++
  s.asks.flatMap (fun (_,a) => a.fits.elim [] Test.words ++ a.count.1.words ++ a.count.2.words) ++ if s.into == "" then [] else [(">zone",s.into)]

namespace Content
variable (c : Content)

/-- All words of the design. What the things hold counts as given. -/
def words_ : List Word :=
  (c.skills.flatMap Skill.words ++ c.reactions.flatMap (fun r => (Act.flats r.does).flatMap Act.words ++ r.bearer.words ++ r.if_.words) ++
  c.states.flatMap (fun s => (Act.flats (s.pulse ++ s.ends)).flatMap Act.words ++ s.falls.words ++ s.stats.flatMap fun (k,a,b) => (">stat",k) :: a.words ++ b.words) ++
  c.things.flatMap fun t => [(">name",t.name),(">kind",t.kind),(">zone",zoneOf t)] ++ t.stats.map (fun x => (">stat",x.1)) ++ t.meters.map (fun x => (">meter",x.1)) ++
    t.goods.map (fun x => (">good",x.1)) ++ (if t.parts.isEmpty then [] else [(">zone","")]) ++
    ((t.fact? "save").filter (· != "")).elim [] fun s => [("skill",s)]).eraseDups

/-- Names that nothing stands behind: a skill, a state, a zone, a stat or a card that no part of the design makes, and two skills or states with one name. Each fault is the kind of word, the word
and a
sentence. -/
def faults : List (String × String × String) :=
  let all := c.words_
  let has (k n : String) : Bool := all.contains (k,n) || c.words.contains n
  let skill (n : String) : Bool := c.skills.any (·.name == n) || c.words.contains n
  let cards := (c.skills.map (·.name)) ++ c.states.map (·.name)
  let twice (kind : String) (l : List String) := (l.eraseDups.filter fun n => 1 < l.count n).map fun n => (kind,n,s!"two entries have the name '{n}'")
  let reads (n : String) : Bool := c.words.contains n || cards.contains n || all.any fun (k,m) => m == n && !k.startsWith ">"
  let known : List String := ["","field"]
  twice "skill" (c.skills.map (·.name)) ++ twice "state" (c.states.map (·.name)) ++
  (all.filterMap fun (k,n) =>
    if k == "skill" && !skill n then some (k,n,s!"no skill has the name '{n}'")
    else if (k == "name" || k == "kind") && !has (">" ++ k) n && !["link","scene"].contains n then some (k,n,s!"nothing has the {k} '{n}'")
    else if k == "zone" && !has ">zone" n && !known.contains n then some (k,n,s!"no card ever goes to the zone '{n}'")
    else if k == "good" && !has ">good" n then some (k,n,s!"nobody has or gets the good '{n}'")
    else if k == "meter" && !has ">meter" n && !c.states.any (·.name == n) && !["place","wait"].contains n && !has ">stat" s!"each:{n}" &&
      !n.startsWith "cool:" then some (k,n,s!"nothing has the meter '{n}'")
    else if k == "hit" && n != "" && !has ">hit" n then some (k,n,s!"no hit has the kind '{n}'")
    else if k == ">meter" && !reads n && !["health","place"].contains n then some ("meter",n,s!"'{n}' is given, but nothing reads it")
    else if k == ">stat" && n.startsWith "can:" && !skill (n.drop 4).toString then some ("skill",(n.drop 4).toString,s!"somebody can learn '{(n.drop 4).toString}', but no skill has this name")
    else if k == ">stat" && n.startsWith "take:" && !has ">hit" (n.drop 5).toString then some ("hit",(n.drop 5).toString,s!"'{n}' has no hit of this kind")
    else none) ++
  (c.states.filterMap fun s => if has ">meter" s.name then none else some ("state",s.name,s!"nothing gives the state '{s.name}'")) ++
  (c.skills.filterMap fun s => if s.learned && !has ">stat" s!"can:{s.name}" then some ("skill",s.name,s!"nobody has or learns '{s.name}'") else none) ++
  c.skills.flatMap fun s => s.asks.filterMap fun (k,_) => if k < s.steps.length then none else some ("ask",s.name,s!"'{s.name}' asks before a step {k} that it does not have")

/-- The world with everything that helps the thing `i` to use a skill: full meters, many goods, no marks, no rests, all skills learned, and a link of somebody else to answer. -/
private def rich (w : World) (s : Skill) (i : Id) : World :=
  let goods := s.costs.filterMap fun | .goods _ g _ => some (g,100000) | _ => none
  let things := w.things.map fun t => if t.gone then t else
    {t with meters := (t.meters.filter fun m => !m.1.startsWith "cool:").map fun (k,m) => (k,if k == "place" then m else {m with value := m.most}),
            stats := (s!"can:{s.name}",1) :: t.stats.filter (fun x => x.1 != "act" && !x.1.startsWith "bar"),
            goods := goods ++ t.goods.filter fun g => !goods.any (·.1 == g.1),
            facts := t.facts.filter fun f => f.1 != "casting"}
  let links := (w.heads.filter fun j => j != i && (w.thing? j).any fun t => t.kind != "scene" && t.kind != "link").toList.take 8 |>.map fun j =>
    ({name := "link",kind := "link",side := ((w.thing? j).map (·.side)).getD "",facts := [("skill","any"),("deed",({skill := "any",this := j} : Deed).text)],ties := [(j,"owner",1)]} : Thing)
  {w with things := (things ++ links.toArray).map fun t =>
      if t.kind == "scene" && ["answer","choice"].contains ((t.fact? "turns").getD "") then {t with gone := true} else t,marks := #[],events := #[],orders := #[]}

/-- Somebody can use the skill in this world with full meters and with each card in the zone that the text asks for. `fits` limits the cards that carry it. -/
def usable (s : Skill) (w : World) (fits : Id → Bool := fun _ => true) : Bool :=
  let zones (l : List Word) : List String := (l.filterMap fun (k,z) => if k == "zone" then some z else none).eraseDups
  let put (z : String) (t : Thing) : Thing := {t with facts := ("zone",z) :: t.facts.filter (·.1 != "zone")}
  let own := zones (s.card.elim [] Test.words)
  let others := zones (s.target.elim [] Test.words ++ s.costs.flatMap Cost.words)
  (w.all.filter fun (_,t) => t.kind != "scene" && t.kind != "link" && zoneOf t == "").any fun (i,_) =>
    let w := rich w s i
    let isCard (t : Thing) : Bool := (t.fact? "zone").any (· != "") && t.parts.isEmpty
    let worlds := w :: others.map fun z => {w with things := w.things.map fun t => if isCard t then put z t else t}
    worlds.any fun w => match s.card with
      | none => !(s.orders w i 1).isEmpty
      | some _ => w.all.any fun (k,t) =>
        fits k && ownerOf t == some i && (if own.isEmpty then [zoneOf t] else own).any fun z =>
          let w := {w with things := w.things.modify k (put z)}
          let l := s.carriers w i
          -- Only this card carries the skill here.
          l.contains k && !(s.orders {w with things := w.things.mapIdx fun j u => if j != k && l.contains j then {u with stats := ("blank",1) :: u.stats} else u} i 1).isEmpty

/-- Skills and cards that nobody can ever use: a cost above every purse, no fitting target, or a card that no skill plays. `worlds` are moments of a game, for example the start and one in the
middle. A
card counts if at least one skill works with it, and a card that only carries reactions or a stat belongs into `words`. -/
def unusable (worlds : List World) : List (String × String) :=
  (c.skills.filterMap fun s => if c.words.contains s.name || worlds.any (usable s ·) then none else some ("skill",s.name)) ++
  let names := ((worlds.flatMap fun w => w.things.toList.filter fun t => !t.gone && t.kind == "card").map (·.name)).eraseDups
  names.filterMap fun n => if c.words.contains n || worlds.any fun w => match w.things.findIdx? (fun t => !t.gone && t.name == n && t.kind == "card") with
    | none => false
    | some k => c.skills.any fun s => s.card.isSome && usable s w (· == k) then none else some ("card",n)

/-! ### Loops -/

/-- An event that a text can cause, with what it says if the text shows it. -/
private abbrev Sign := String × Option String
private def signs (name : String) : Act → List Sign
  | .hit _ _ k .. => [("hit",some (if k == "" then name else k)),("empty",some "health"),("evaded",none),("parried",none),("guarded",none)]
  | .fill _ m _ | .give _ m .. | .limit _ m .. => [("empty",some m),("full",some m)]
  | .move _ z .. | .turnUp _ _ _ z .. => [("moved",some s!">{z}")]
  | .draw _ _ _ z _ => [("moved",some s!">{z}"),("drawn",none),("short",none)]
  | .destroy _ => [("moved",some ">grave"),("destroyed",none),("empty",some "health"),("gone",none)]
  | .spawn .. | .copy .. => [("born",none)]
  | .remove _ => [("gone",none)]
  | .deal _ _ g _ => [("dealt",some g),("refused",some g)]
  | .event k _ _ _ x => [(k,some x)]
  | .queue .. => [("linked",none)]
  | .ask _ => [("settled",none)]
  | .deny _ => [("denied",none)]
  | _ => []
/-- A condition about the words of an event: yes, no, or nobody knows. -/
private def says3 (what : Option String) : Test → Option Bool
  | .yes => some true
  | .says s => what.bind fun x => if x.startsWith ">" && !s.startsWith ">" then none else some (says? x s)
  | .and a b => match says3 what a,says3 what b with | some false,_ | _,some false => some false | some true,some true => some true | _,_ => none
  | .or a b => match says3 what a,says3 what b with | some true,_ | _,some true => some true | some false,some false => some false | _,_ => none
  | .not a => (says3 what a).map (!·)
  | _ => none
/-- Meters that must not be empty for this condition. -/
private def holds : Test → List String
  | .le (.lit x) (.level _ m) => if 0 < x then [m] else []
  | .and a b => holds a ++ holds b
  | _ => []
private structure Node where
  name : String
  on : Option (String × Test)
  acts : List Act
  needs : List String := []
private def less (l : List Act) : List String := l.filterMap fun | .fill _ m (.lit x) => if x < 0 then some m else none | .fill _ m (.sub (.lit 0) _) => some m | .cure _ m => some m | _ => none
private def more (l : List Act) : List String :=
  l.filterMap fun | .fill _ m (.lit x) => if x < 0 then none else some m | .fill _ _ (.sub (.lit 0) _) => none | .fill _ m _ | .give _ m .. => some m | _ => none

/-- Reactions and skills that can start each other for ever, each loop as the list of its names. A reaction without a name has its place in the list and its event. A loop that pays with a meter which
nothing in it fills again is not listed. -/
def loops : List (List String) := Id.run do
  let nodes : Array Node := (c.reactions.zipIdx.map fun (r,k) =>
      ({name := if r.name == "" then s!"{r.on} {k}" else r.name,on := some (r.on,r.if_),acts := Act.flats r.does,needs := holds r.bearer ++ holds r.if_} : Node)).toArray ++
    (c.skills.map fun s => ({name := s.name,on := none,acts := s.steps.flatMap Act.flats} : Node)).toArray
  let next (n : Node) : List Nat :=
    let signs := n.acts.flatMap (signs n.name)
    (List.range nodes.size).filter fun j => (nodes[j]?).any fun m => match m.on with
      | none => n.acts.any fun | .use _ s .. | .queue _ s .. | .order _ s .. => s == m.name | _ => false
      | some (on,if_) => signs.any fun (k,what) => k == on && says3 what if_ != some false
  let edges := nodes.map next
  let mut out : Array (List Nat) := #[]
  for start in [0:nodes.size] do
    -- The shortest way back.
    let mut front : List (List Nat) := [[start]]
    let mut seen : List Nat := []
    for _ in [0:nodes.size] do
      let mut later := []
      for way in front do
        let now := way.headD 0
        for j in edges.getD now [] do
          if j == start then
            let loop := way.reverse
            if !out.any fun l => l.length == loop.length && l.all loop.contains then out := out.push loop
            later := []
            break
          if !seen.contains j then
            seen := j :: seen
            later := (j :: way) :: later
        if out.any (·.contains start) then break
      front := if out.any (·.contains start) then [] else later
  return (out.toList.filter fun l =>
    let all := l.filterMap (nodes[·]?)
    !all.any fun n => n.needs.any fun m => (less n.acts).contains m && !all.any fun n => (more n.acts).contains m).map fun l => l.filterMap fun k => (nodes[k]?).map (·.name)

end Content

/-! ## Decks -/

/-- A limit for a deck. Among the cards that fit, the sum of `value` lies between `least` and `most`. Without `value` it is their number. With `each` the limit holds for the cards of each name
alone, and
`own` gives a card another greatest number. `if_` asks the whole deck whether the limit holds at all.

So one kind of entry says the size, the copies, the cards with a rank, the points of a deck, the colors that go with a leader, and a card that asks for a deck without doubles. -/
structure Limit where
  words : String
  fits : Thing → Bool := fun _ => true
  value : Thing → Float := fun _ => 1
  least : Float := 0
  most : Float := 1e9
  each : Bool := false
  own : Thing → Option Float := fun _ => none
  if_ : List Thing → Bool := fun _ => true

/-- What breaks the limits of a deck, in words. -/
def deckFaults (limits : List Limit) (cards : List Thing) : List String := limits.flatMap fun l =>
  if !l.if_ cards then [] else
  let all := cards.filter l.fits
  let show_ (x : Float) : String := if x == x.round then toString x.toInt64 else toString x
  let judge (name : String) (most : Float) (cards : List Thing) : List String :=
    let n := cards.foldl (fun n t => n + l.value t) 0
    if n < l.least then [s!"{l.words}{name}: {show_ n}, at least {show_ l.least}"] else if most < n then [s!"{l.words}{name}: {show_ n}, at most {show_ most}"] else []
  if l.each then (all.map (·.name)).eraseDups.flatMap fun n =>
    let same := all.filter (·.name == n)
    judge s!" {n}" ((same.head?.bind l.own).getD l.most) same
  else judge "" l.most all

end Gamelib.World.Rules.Turns
