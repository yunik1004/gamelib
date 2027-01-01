import Gamelib.World.Rules.PeopleBase

/-! Votes, secret roles and secret acts, and computer players who suspect and vote.

A group, a council, a crew or a whole village can vote: it is a thing without parts, and its members have the tie `member`. Roles are facts, so each other rule can ask for them. The player's screen
must hide the facts `role` and `team` of others. -/

namespace Gamelib.World.Rules.People

/-! ## Votes -/

/-- What happens if two choices have the same number. `chance` takes one of them. -/
inductive Draw where | nobody | chance | again | all deriving Repr, BEq, Inhabited

/-- A kind of vote. A choice is a member or a word of `words`. The choice that wins needs more than the part `more` of the votes that were given, or of all votes with `whole`. An empty choice
passes, if `pass` allows it. The stat `votes` is the weight of a voter.
`need` can turn the counts into another result, for example `Motion.fails`. With `hidden` the events name no voter. -/
structure Motion where
  name : String
  words : List String := []
  people : Bool := false
  who : Ask := Ask.any
  more : Float := 0
  whole : Bool := false
  draw : Draw := .nobody
  pass : Bool := true
  hidden : Bool := false
  need : Option (List (String × Float) → Option String) := none
  does : World → Id → String → List Change := fun _ _ _ => []

/-- A secret mission fails if at least `n` cards say `no`. -/
def Motion.fails (n : Float) (l : List (String × Float)) : Option String := some (if n ≤ ((l.find? (·.1 == "no")).map (·.2)).getD 0 then "no" else "yes")

/-- An open vote. The choice of a member is its number as a word. -/
structure Poll where
  group : Id
  motion : String
  ends : Float
  ballots : List (Id × String) := []
  only : List String := []
  deriving Repr, Inhabited

/-- The sums of the choices, the highest first. -/
def tally (weight : Id → Float) (l : List (Id × String)) : List (String × Float) :=
  ((l.map (·.2)).filter (· != "")).eraseDups.map (fun c => (c,l.foldl (fun s (i,x) => if x == c then s + weight i else s) 0)) |>.mergeSort fun a b => b.2 ≤ a.2

/-- The order `convene` of a leader or of the group itself begins the vote `what` in the group `target` for `amount` seconds. The order `vote` names the choice: `target`, or a word in `what`.
Everybody can change a vote until the end.
The vote ends early when all have voted. Events: `vote` for each ballot, and at the end `voted` with the group, the result in `what` and its member in `whom`. An empty result means nobody. -/
def votes (l : List Motion) : Rule (List Poll) := .keep "votes" (fun _ => []) fun w s => if s.isEmpty && !w.orders.any (·.verb == "convene") then (#[],s) else Id.run do
  let mut s := s
  let mut out := #[]
  let mut dice := w.dice "votes"
  let voters (m : Motion) (g : Id) := (members w g).filter fun (i,_) => m.who w i
  for o in w.orders do
    if o.verb == "convene" then
      let some g := o.target | continue
      if leads w o.who g && l.any (·.name == o.what) && !s.any (·.group == g) then
        s := {group := g,motion := o.what,ends := w.time + o.amount} :: s
        out := out.push (.event {kind := "convened",who := some o.who,whom := some g,what := o.what})
      else out := out.push (.event {kind := "unable",who := some o.who,whom := some g,what := o.what})
    else if o.verb == "vote" then
      let choice := match o.target with | some j => toString j | none => o.what
      let fits (p : Poll) : Bool := (l.find? (·.name == p.motion)).any fun m => 0 < rank w o.who p.group && m.who w o.who && (p.only.isEmpty || choice == "" || p.only.contains choice) &&
        if choice == "" then m.pass else m.words.contains choice && o.target.isNone || m.people && o.target.any (0 < rank w · p.group)
      match s.find? fits with
      | none => out := out.push (.event {kind := "unable",who := some o.who,whom := o.target,what := "vote"})
      | some p =>
        s := s.map fun q => if q.group == p.group then {q with ballots := (o.who,choice) :: q.ballots.filter (·.1 != o.who)} else q
        let hidden := (l.find? (·.name == p.motion)).any (·.hidden)
        out := out.push (.event {kind := "vote",who := if hidden then some p.group else some o.who,whom := if hidden then none else o.target,what := if hidden then p.motion else choice})
  let mut left := []
  for p in s do
    let some m := l.find? (·.name == p.motion) | continue
    let all := voters m p.group
    let ballots := p.ballots.filter fun (i,_) => all.any (·.1 == i)
    if w.time < p.ends && ballots.length < all.size then left := p :: left; continue
    let weight (i : Id) : Float := w.stat i "votes" 1
    let count := tally weight ballots
    let base := if m.whole then all.foldl (fun s (i,_) => s + weight i) 0 else ballots.foldl (fun s (i,_) => s + weight i) 0
    let top := count.filter fun (_,n) => some n == (count.head?.map (·.2)) && m.more*base < n
    let (one,d) := pick dice top.toArray
    dice := d
    if m.need.isNone && m.draw == .again && 1 < top.length && p.only.isEmpty then
      left := {p with ballots := [],only := top.map (·.1),ends := w.time + max 1 (p.ends - w.time)} :: left
      out := out.push (.event {kind := "convened",who := some p.group,whom := some p.group,what := m.name})
      continue
    let result : List String := match m.need with
      | some f => (f count).toList
      | none => match top with
        | [] => []
        | [(x,_)] => [x]
        | l => match m.draw with | .all => l.map (·.1) | .chance => (one.map (·.1)).toList | _ => []
    for r in if result.isEmpty then [""] else result do
      let n := ((count.find? (·.1 == r)).map (·.2)).getD 0
      out := out.push (.event {kind := "voted",who := some p.group,whom := if m.people then r.toNat? else none,amount := n,what := if r == "" then m.name else s!"{m.name}={r}"})
      if r != "" then out := out ++ (m.does w p.group r).toArray
  return (out,left)

/-! ## Secret roles -/

/-- The order `cast` of a leader of the group `target` deals the roles to the members by chance. They become the facts `role` and `team`. Somebody who knows a role gets the fact `knows:role:ID`.
The marks of a role come from the rule itself. -/
def roles (l : List Role) : Rule Unit := .of "roles" fun w => Id.run do
  let mut out := #[]
  for o in w.orders do
    if o.verb != "cast" then continue
    let some g := o.target | continue
    if !leads w o.who g then out := out.push (.event {kind := "unable",who := some o.who,whom := some g,what := "cast"}); continue
    let mut left := (members w g).map (·.1)
    let mut dice := w.dice "roles"
    let mut cast : Array (Id × Role) := #[]
    for r in l.filter (0 < ·.count) ++ l.filter (·.count == 0) do
      for _ in [0:if r.count == 0 then left.size else r.count] do
        let (i?,d) := pick dice left
        dice := d
        if let some i := i? then
          cast := cast.push (i,r)
          left := left.filter (· != i)
    for (i,r) in cast do
      out := out ++ #[.learn i "role" r.name,.learn i "team" r.team,.learn i s!"knows:role:{i}" r.name]
      for (j,x) in cast do if j != i && (r.sees.contains x.team || r.sees.contains x.name) then out := out.push (.learn i s!"knows:role:{j}" x.name)
    out := out.push (.event {kind := "cast",who := some g,amount := cast.size.real})
  if l.any (!·.stats.isEmpty) then
    for h : i in [0:w.things.size] do
      if let some r := (w.things[i].fact? "role").bind fun n => l.find? (·.name == n) then
        if !w.things[i].gone then for (s,x) in r.stats do out := out.push (.mark {who := i,stat := s,times := 1,plus := x})
  return out

/-- What a secret act does when the time is over. -/
inductive Deed where
  /-- The target cannot act. -/
  | block
  /-- The target is safe from strikes. -/
  | guard
  /-- The one who acts learns the role, or only the team. -/
  | look (team : Bool)
  /-- The two change their roles. -/
  | rob
  /-- The target gets this harm. All who strike with the same power choose one target by most votes. -/
  | strike (harm : Float)
  /-- Something else. -/
  | other (does : World → Id → Id → List Change)

/-- A power of a role: an order `verb` with a target while `open_` holds, for example in the night. Lower numbers come first when all happens. `again` allows the same target twice in a row, `self`
the own person. `uses` limits the number. -/
structure Power where
  verb : String
  role : String
  deed : Deed
  first : Nat := 0
  again : Bool := true
  self : Bool := false
  uses : Nat := 1000000

/-- The chosen acts, the last target of each power, and the number of uses. -/
structure Night where
  chosen : List (Id × String × Id) := []
  last : List (Id × String × Id × Nat) := []
  was : Bool := false
  deriving Inhabited

/-- Secret acts happen together when `open_` ends. `open_` can ask the calendar, for example `today w "phase" == "night"`. Events: `looked`, `saved`, `struck`, and `chose` without the target. -/
def nights (l : List Power) (open_ : World → Bool) : Rule Night := .keep "nights" (fun _ => {}) fun w s => Id.run do
  let now := open_ w
  let mut s := s
  let mut out := #[]
  for o in w.orders do
    let some p := l.find? (·.verb == o.verb) | continue
    let some j := o.target | continue
    let old := s.last.find? fun (i,v,_) => i == o.who && v == p.verb
    if !now || (w.thing? o.who).all (·.fact? "role" != some p.role) || (w.thing? j).isNone || !p.self && j == o.who || old.any fun (_,_,k,n) => p.uses ≤ n || !p.again && k == j then
      out := out.push (.event {kind := "unable",who := some o.who,what := o.verb})
    else
      s := {s with chosen := (o.who,p.verb,j) :: s.chosen.filter fun (i,v,_) => !(i == o.who && v == p.verb)}
      out := out.push (.event {kind := "chose",who := some o.who,what := p.verb})
  if s.was && !now then
    let mut blocked : List Id := []
    let mut safe : List Id := []
    let mut cards := fun (i : Id) => ((w.thing? i).map fun t => ((t.fact? "role").getD "",(t.fact? "team").getD "")).getD ("","")
    for p in l.mergeSort fun a b => a.first ≤ b.first do
      let gone := blocked
      let acts := s.chosen.filter fun (i,v,_) => v == p.verb && !gone.contains i && (w.thing? i).isSome
      if let .strike harm := p.deed then
        -- One target for all who share the power.
        if let some (c,_) := (tally (fun _ => 1) (acts.reverse.map fun (i,_,j) => (i,toString j))).head? then
          if let (some j,some i) := (c.toNat?,(acts.find? fun (_,_,j) => toString j == c).map (·.1)) then
            if safe.contains j then out := out.push (.event {kind := "saved",whom := some j,what := p.verb})
            else out := out ++ #[.hit {target := j,amount := harm,source := some i,kind := p.verb},.event {kind := "struck",whom := some j,what := p.verb}]
        continue
      for (i,_,j) in acts do
        match p.deed with
        | .block => blocked := j :: blocked
        | .guard => safe := j :: safe
        | .look team => out := out ++ #[.learn i s!"knows:{if team then "team" else "role"}:{j}" (if team then (cards j).2 else (cards j).1),.event {kind := "looked",who := some i,whom := some j}]
        | .rob =>
          let (a,b) := (cards i,cards j)
          let old := cards
          cards := fun k => if k == i then b else if k == j then a else old k
          out := out ++ #[.learn i "role" b.1,.learn i "team" b.2,.learn j "role" a.1,.learn j "team" a.2,.learn i s!"knows:role:{i}" b.1]
        | .strike _ => pure ()
        | .other f => out := out ++ (f w i j).toArray
    for (i,v,j) in s.chosen do
      let n := ((s.last.find? fun (a,b,_) => a == i && b == v).map (·.2.2.2)).getD 0
      s := {s with last := (i,v,j,n+1) :: s.last.filter fun (a,b,_) => !(a == i && b == v)}
    s := {s with chosen := []}
  return (out,{s with was := now})

/-! ## Computer players -/

/-- How a listener weighs a claim about somebody: the evidence in points, 10 points for a factor of 10. An honest speaker is wrong with the chance `error`. `liar` is the part of the others that
lies, in the eyes of the listener. A claim is worth nothing if half of all
speakers lie, and it speaks for the accused if more do. -/
def evidence (error liar : Float) : Float := let p := max 0.001 (min 0.999 ((1 - liar)*(1 - error) + liar*error)); 10*Float.log10 (p/(1 - p))

/-- Each listener with the stat `voter` changes the tie `suspect` after each claim `team:ID=VALUE` or `role:ID=VALUE` in an event `told`. `bad` lists the values that speak against somebody. The own
suspicion of the speaker makes the claim weaker. It uses only the words and its own ties and facts. -/
def suspicions (bad : List String) (error : Float := 0.05) (liar : Float := 0.25) : Rule Unit := .of "suspicions" fun w => w.events.filterMap fun e => if e.kind != "told" then none else do
  let j ← e.whom
  let i ← e.who
  let t ← w.thing? j
  guard (0 < t.base "voter")
  let [k,v] := e.what.splitOn "=" | none
  let [what,who] := k.splitOn ":" | none
  let a ← who.toNat?
  guard ((what == "team" || what == "role") && a != j && a != i)
  let odds := (10 : Float).pow (t.tie i "suspect"/10)*liar/(1 - liar)
  let x := evidence error (min 0.99 (odds/(1 + odds)))
  return .tie j a "suspect" (if bad.contains v then x else -x)

/-- A computer voter. It votes after `wait` seconds, and with the chance `slips` for a random member. An honest one takes the known enemy, or else the member with the most suspicion above `least`.
Somebody of `bad` votes for a member whom it does not know as a friend, the most suspected one. -/
def voters (motion : String) (bad : List String) (wait : Float := 2) (slips : Float := 0.1) (least : Float := 0) : Rule (List (Id × Id × Float)) := .keep "voters" (fun _ => []) fun w s => Id.run do
  let mut s := s
  let mut out := #[]
  for e in w.events do
    if e.kind == "convened" && e.what == motion then
      if let some g := e.whom then for (i,_) in members w g do if (w.thing? i).any (0 < ·.base "voter") then s := (i,g,w.time + wait) :: s
  if s.isEmpty then return (out,s)
  let mut dice := w.dice "voters"
  for (i,g,at_) in s do
    if w.time < at_ then continue
    let some t := w.thing? i | continue
    let all := (members w g).filterMap fun (j,_) => if j == i then none else some j
    let known (j : Id) : Option Bool := (["team","role"].findSome? fun k => (t.fact? s!"knows:{k}:{j}").filter (· != "")).map bad.contains
    let mine := bad.contains ((t.fact? "team").getD "") || bad.contains ((t.fact? "role").getD "")
    let want (j : Id) : Option Float := match known j with
      | some true => if mine then none else some 1000
      | some false => if mine then some (t.tie j "suspect") else none
      | none => some (t.tie j "suspect")
    let list := all.filterMap fun j => (want j).bind fun x => if mine || least < x then some (j,x) else none
    let top := list.foldl (fun m (_,x) => max m x) (-1e9)
    let (best,d) := pick dice ((list.filter (·.2 == top)).map (·.1))
    let (slip,d) := odds d slips
    let (any_,d) := pick d all
    dice := d
    let target := if slip then any_ else best
    out := out.push (.order {who := i,verb := "vote",target})
  return (out,s.filter fun (_,_,at_) => w.time < at_)

/-- A computer player with the stat `voter` and a secret role, in the group `group`. When the time of `open_` begins, it uses each power of its role: a strike against a member whom it does not know
as a friend, a look at the most suspected member
that it does not know, and a guard for the least suspected one. When the time ends, somebody who knows an enemy says so to all near as a claim `team:ID=VALUE`. Somebody of `bad` accuses a random
stranger with the chance `bluffs`. That needs the stat `lies` if a rule about talk
checks the words. Equal members are taken by chance. It reads its own facts and ties and the list of members. -/
def schemers (l : List Power) (open_ : World → Bool) (bad : List String) (group : String) (bluffs : Float := 0.5) : Rule (Bool × Option Float) :=
    .keep "schemers" (fun _ => (false,none)) fun w (was,speak) => Id.run do
  let now := open_ w
  -- The words come one second after the end, when the looks have told their results.
  let speak := if was && !now then some (w.time + 1) else if now then none else speak
  let talks := speak.any (· ≤ w.time)
  if !talks && (!now || was) then return (#[],(now,speak))
  let some g := w.find? group | return (#[],(now,none))
  let all := (members w g).map (·.1)
  let mut out := #[]
  let mut dice := w.dice "schemers"
  for i in all do
    let some t := w.thing? i | continue
    if t.base "voter" ≤ 0 then continue
    let evil := bad.contains ((t.fact? "team").getD "") || bad.contains ((t.fact? "role").getD "")
    let known (j : Id) : Option String := ["team","role"].findSome? fun k => (t.fact? s!"knows:{k}:{j}").filter (· != "")
    let others := all.filter (· != i)
    if now then
      for p in l do
        if t.fact? "role" != some p.role then continue
        let list := match p.deed with
          | .strike _ | .block | .other _ | .rob => others.filter fun j => (known j).all fun v => bad.contains v != evil
          | .look _ => others.filter fun j => (known j).isNone
          | .guard => others
        let sign : Float := if p.deed matches .guard then -1 else 1
        let top := list.foldl (fun m j => max m (sign*t.tie j "suspect")) (-1e9)
        let (j?,d) := pick dice (list.filter fun j => sign*t.tie j "suspect" == top)
        dice := d
        if let some j := j? then out := out.push (.order {who := i,verb := p.verb,target := some j})
    else if evil then
      let (yes,d) := odds dice bluffs
      let (j?,d) := pick d (others.filter fun j => (known j).all (!bad.contains ·))
      dice := d
      if let (true,some j,some v) := (yes,j?,bad.head?) then out := out.push (.order {who := i,verb := "say",what := s!"claim team:{j}={v}"})
    else if let some (j,k,v) := others.toList.findSome? fun j => ["team","role"].findSome? fun k => ((t.fact? s!"knows:{k}:{j}").filter bad.contains).map (j,k,·) then
      out := out.push (.order {who := i,verb := "say",what := s!"claim {k}:{j}={v}"})
  return (out,(now,none))

end Gamelib.World.Rules.People
