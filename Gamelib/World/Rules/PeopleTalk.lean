import Gamelib.World.Rules.PeopleWords

/-! Talk, knowledge and rumors. The free text can come from a person or from a language model outside. The text alone changes nothing. Its acts are short and exact, and the rule accepts or refuses
them.

What somebody knows is a fact `knows:KEY`, and what somebody believes after the words of others is `hears:KEY`. What somebody has claimed is `said:KEY`. The value is a word, such as `thief` and `c`.
So a mystery, a secret role, a price and the way to a town are all the same. The rule finds a secret in free text only by its words. It sees no hint and no meaning. -/

namespace Gamelib.World.Rules.People

/-- Something that the one who knows it does not tell before `opens` holds for the speaker and the listener. `spoken` lists words that give it away in free text. -/
structure Secret where
  key : String
  spoken : List String := []
  opens : World → Id → Id → Bool := fun _ _ _ => false

/-- `reach` is how far words go in meters, and a thing without a body hears and speaks everywhere. `length` is the most letters, `acts` the most acts, and `apart` the least seconds between two
words of one speaker.
Somebody believes a claim if the tie `axis` to the speaker is at least `trust`. Somebody caught in a lie loses `caught` of it. A kind word changes it by at most `warmth` in `apart` seconds, and the
same words never twice. `deeds` lists the verbs of the orders that can be part of a talk. -/
structure Manners where
  reach : Float := 8
  length : Nat := 600
  acts : Nat := 4
  apart : Float := 1
  axis : String := "liking"
  trust : Float := 0
  caught : Float := 20
  warmth : Float := 5
  secrets : List Secret := []
  deeds : List String := ["offer","accept","refuse","give","propose","consent","decline"]

/-- Why an act is not allowed, or nothing. -/
def Manners.refuse? (m : Manners) (w : World) (i j : Id) (a : Act) : Option String := match w.thing? i with
  | none => some "gone"
  | some t =>
    let secret (k : String) (v : String) : Bool := knows? t k == some v && m.secrets.any fun s => s.key == k && !s.opens w i j
    let turned (k v : String) : Bool := (t.fact? s!"said:{k}").any fun x => x != "" && x != v
    match a with
    | .claim k v => if secret k v then some "secret" else if turned k v then some "turned" else match knows? t k with
      | some x => if x == v || 0 < w.stat i "lies" then none else some "lie"
      | none => if believes? t k == some v || 0 < w.stat i "lies" then none else some "ignorant"
    | .guess k v => if secret k v then some "secret" else if (knows? t k).isSome then some "lie" else none
    | .reveal k v => if secret k v then some "secret" else if knows? t k == some v && 0 < t.count s!"proof:{k}" then none else some "unproved"
    | .ask _ => none
    | .warm n | .feel n => if n.natAbs ≤ 100 then none else some "too much"
    | .deed v _ => if m.deeds.contains v then none else some "forbidden"
/-- The free text gives away a secret that the speaker knows. -/
def Manners.leaks (m : Manners) (w : World) (i j : Id) (text : String) : Bool := (w.thing? i).any fun t =>
  let s := tidy text
  m.secrets.any fun x => (knows? t x.key).isSome && !x.opens w i j && x.spoken.any (phrase s ·)

/-- The order `say` with words in `what` speaks to `target`, or to all near without one. A group as the target passes them on to its members. The whole words are refused if one act is. Then only an
event `unsaid` with the
reason comes. Somebody with a stat `act` of 0 is silent, so a rule about turns can give the word to one after the other. Other events: `said` with the words, `asked` with the key, `told` for each
listener and claim, and `caught` if a listener knows better. -/
def talk (m : Manners := {}) : Rule (List (Id × Float × String)) := .keep "talk" (fun _ => []) fun w s => Id.run do
  let mut s := s
  let mut out := #[]
  for o in w.orders do
    if o.verb != "say" then continue
    let i := o.who
    let some t := w.thing? i | continue
    let no (why : String) : Change := .event {kind := "unsaid",who := some i,whom := o.target,what := why}
    if w.stat i "act" 1 ≤ 0 then out := out.push (no "turn"); continue
    let old := s.find? (·.1 == i)
    let some (acts,text) := words? o.what | out := out.push (no "unclear"); continue
    if m.length < o.what.length || m.acts < acts.length then out := out.push (no "long"); continue
    if old.any fun (_,at_,x) => w.time < at_ + m.apart || x == o.what then out := out.push (no "again"); continue
    let hearers : Array Id := match o.target with
      | none => if t.parts.isEmpty then #[] else around w t.at_ m.reach fun j u => j != i && (0 < u.legs || !u.facts.isEmpty)
      | some j => match w.thing? j with
        | some u => if u.parts.isEmpty && (0 < rank w i j) then (members w j).filterMap fun (k,_) => if k == i then none else some k else if close w i j m.reach then #[j] else #[]
        | none => #[]
    if hearers.isEmpty && o.target.isSome then out := out.push (no "far"); continue
    if let some why := hearers.toList.findSome? fun j => if m.leaks w i j text then some "secret" else acts.findSome? (m.refuse? w i j) then out := out.push (no why); continue
    s := (i,w.time,o.what) :: s.filter (·.1 != i)
    out := out.push (.event {kind := "said",who := some i,whom := o.target,at_ := t.at_,what := o.what})
    for a in acts do
      match a with
      | .claim k v | .reveal k v => out := out.push (.learn i s!"said:{k}" v)
      | .deed verb what => out := out.push (.order {who := i,verb,target := o.target,what})
      | _ => pure ()
    for j in hearers do
      let some u := w.thing? j | continue
      let false_ (a : Act) : Bool := match a with | .claim k v => (knows? u k).any (· != v) | _ => false
      let lied := acts.any false_
      if lied then out := out ++ #[.tie j i m.axis (-m.caught),.event {kind := "caught",who := some j,whom := some i,what := o.what}]
      for a in acts do
        match a with
        | .claim k v | .guess k v =>
          out := out.push (.event {kind := "told",who := some i,whom := some j,what := s!"{k}={v}"})
          if (knows? u k).isNone && m.trust ≤ u.tie i m.axis && (a matches .claim .. || (believes? u k).isNone) then
            out := out ++ #[.learn j s!"hears:{k}" v,.learn j s!"from:{k}" (toString i)]
        | .reveal k v => out := out ++ #[.learn j s!"knows:{k}" v,.learn j s!"from:{k}" (toString i),.event {kind := "told",who := some i,whom := some j,what := s!"{k}={v}"}]
        | .ask k => out := out.push (.event {kind := "asked",who := some i,whom := some j,what := k})
        | .warm n =>
          let x := max (-m.warmth) (min m.warmth n.toFloat)
          if !(lied && 0 < x) then out := out.push (.tie j i m.axis x)
        | .deed .. => pure ()
        | .feel n => if hearers.size == 1 then out := out.push (.tie i j m.axis (max (-m.warmth) (min m.warmth n.toFloat)))
  return (out,s)

/-- Who sees an event within `far` meters learns from it. `learns` gives a key and a value, for example who took what. The ones who did it and to whom it was done know it too. -/
structure Witness where
  kind : String
  far : Float := 20
  learns : World → Event → Option (String × String)

def witnesses (l : List Witness) : Rule Unit := .of "witnesses" fun w => Id.run do
  let mut out := #[]
  for e in w.events do
    for x in l do
      if x.kind != e.kind then continue
      let some (k,v) := x.learns w e | continue
      let place := ((e.who.bind w.thing?).map (·.at_)).getD e.at_
      let see := around w place x.far fun j t => 0 < t.legs && some j != e.who && some j != e.whom
          && match e.who with | some a => w.sees j a x.far | none => (w.ray t.at_ (place - t.at_).unit (max 0 ((place - t.at_).length - 0.1)) (· == j)).isNone
      for j in see ++ (e.who.toArray ++ e.whom.toArray) do out := out ++ #[.learn j s!"knows:{k}" v,.learn j s!"from:{k}" "saw"]
  return out

/-- Each `every` seconds somebody tells somebody near, or a friend by the tie `axis` above `close_`, one thing that the listener does not know, with the chance `tells`. Keys begin with one of
`about`. With the chance `errs`
the value becomes another one that is told about the same key. A listener who trusts less than `trust` believes nothing. People keep `secrets` keys for themselves. -/
structure Rumors where
  every : Float
  about : List String
  tells : Float := 0.3
  errs : Float := 0
  reach : Float := 5
  axis : String := "liking"
  close_ : Float := 50
  trust : Float := 0
  secrets : List String := []

def rumors (r : Rumors) : Rule Unit := .of "rumors" fun w => if !due w r.every then #[] else Id.run do
  let mut out := #[]
  let mut dice := w.dice "rumors"
  let mut told : List (Id × String) := []
  let news (t : Thing) : List (String × String) := t.facts.filterMap fun (k,v) =>
    let key := if k.startsWith "knows:" || k.startsWith "hears:" then (k.drop 6).toString else ""
    if v == "" || key == "" || r.secrets.contains key || !r.about.any (key.startsWith ·) then none else some (key,v)
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.facts.isEmpty || away? t then continue
    let all := news t
    if all.isEmpty then continue
    let friends := (t.ties.filterMap fun (j,a,x) => if a == r.axis && r.close_ ≤ x then some j else none).toArray
    let near := if t.parts.isEmpty then friends else friends ++ around w t.at_ r.reach fun j u => j != i && 0 < u.legs
    let (yes,d) := odds dice r.tells
    let (j?,d) := pick d near
    dice := d
    let some j := j? | continue
    let some u := w.thing? j | continue
    if !yes || u.tie i r.axis < r.trust then continue
    let (x?,d) := pick dice (all.filter fun (k,_) => (believes? u k).isNone && !told.contains (j,k)).toArray
    let (wrong,d) := odds d r.errs
    dice := d
    let some (k,v) := x? | continue
    let others := if !wrong then #[] else w.things.filterMap fun x => (believes? x k).filter (· != v)
    let (other,d) := pick dice others
    dice := d
    told := (j,k) :: told
    out := out ++ #[.learn j s!"hears:{k}" (other.getD v),.learn j s!"from:{k}" (toString i),.event {kind := "rumor",who := some i,whom := some j,what := s!"{k}={other.getD v}"}]
  return out
where away? (t : Thing) : Bool := t.fact? "away" == some "yes"

/-- Somebody with the stat `answers` replies to a question with its own knowledge: the truth if the tie `axis` to the one who asks is at least `least`, and otherwise nothing. Somebody with the stat
`lies` who knows the value tells
another value that it has heard, or the one of `cover`. -/
def answers (axis : String := "liking") (least : Float := 0) (cover : World → Id → String → Option String := fun _ _ _ => none) : Rule Unit := .of "answers" fun w => w.events.filterMap fun e =>
  if e.kind != "asked" then none else do
    let i ← e.whom
    let j ← e.who
    let t ← w.thing? i
    guard (0 < t.base "answers" && least ≤ t.tie j axis)
    let v ← if 0 < t.base "lies" then (t.fact? s!"said:{e.what}").filter (· != "") |>.orElse fun _ => (cover w i e.what).orElse fun _ => believes? t e.what else believes? t e.what
    return .order {who := i,verb := "say",target := some j,what := s!"claim {e.what}={v}"}

/-! ## Lines that people say by themselves -/

/-- A line of a pool. Somebody of `who` can say it. It comes once in `rest` seconds for the same speaker, and with the chance `often` each time. -/
structure Line where
  text : String
  who : Ask
  rest : Float := 600
  often : Float := 1

/-- Each `every` seconds, one thing in the same `reach` meters says a line, the first one that fits. Nobody speaks for `apart` seconds after a line near. The line is the event `line`, and no order
to talk. -/
def chatter (l : List Line) (every : Float := 1) (reach : Float := 15) (apart : Float := 5)
    : Rule (List (Id × Nat × Float)) := .keep "chatter" (fun _ => []) fun w s => if !due w every then (#[],s) else Id.run do
  let mut out := #[]
  let mut dice := w.dice "chatter"
  let long := l.foldl (fun m x => max m x.rest) apart
  let mut s := s.filter fun (_,_,at_) => w.time < at_ + long
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.kind == "" then continue
    let quiet (s : List (Id × Nat × Float)) := !s.any fun (j,_,at_) => w.time < at_ + apart && (j == i || (w.thing? j).any fun u => (u.at_ - t.at_).length ≤ reach)
    if !quiet s then continue
    for (x,k) in l.zipIdx do
      if s.any (fun (j,n,at_) => j == i && n == k && w.time < at_ + x.rest) || !x.who w i then continue
      let (yes,d) := odds dice x.often
      dice := d
      if yes then
        s := (i,k,w.time) :: s
        out := out.push (.event {kind := "line",who := some i,at_ := t.at_,what := x.text})
        break
  return (out,s)

end Gamelib.World.Rules.People
