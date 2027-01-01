import Gamelib.World.Rules.PeopleBase

/-! Groups with members and ranks, agreements between two, feelings that grow and fade, people who come and go, and queues that form matches.

A group is a thing without parts: a guild, a party, a family, a company or a nation. The tie `member` of a member holds the rank. An agreement is a pair of ties, so friends, leagues, marriages,
peace and
loyalty to a lord are all one rule. -/

namespace Gamelib.World.Rules.People

/-! ## Groups -/

/-- `cost` pays for a new group. `side` gives the name of the group to its members as their side. An invitation holds for `patience` seconds. -/
structure Groups where
  kind : String := "group"
  cost : Bill := []
  side : Bool := false
  patience : Float := 60
  stats : List (String × Float) := []

/-- The memory holds groups that are about to come, with their founder, and the open invitations. -/
structure Books where
  coming : List (String × Id × Float) := []
  asked : List (Id × Id × Float) := []
  deriving Inhabited

/-- Orders:
* `found`: make the group `what`. A name can exist only once. The founder gets the rank 3.
* `invite`: ask `target` into the group `what`. It needs the rank of the stat `rank` of the group, 2 without it.
* `enlist`: go into the group `target`, with an invitation or if the stat `free` of the group is above zero.
* `resign`: leave the group `target`. `expel` and `promote` change the member `target` of the group `what`, who must have a lower rank. `amount` is the new rank, and only rank 3 can give rank 3.
The stat `places` of a group limits its members and `least` the stat `level` of a new one. Somebody can be in many groups of different kinds, but in one of this kind. -/
def groups (g : Groups := {}) : Rule Books := .keep s!"groups {g.kind}" (fun _ => {}) fun w s => Id.run do
  let mut s := if s.asked.isEmpty && s.coming.isEmpty then s else {coming := s.coming.filter (w.time < ·.2.2),asked := s.asked.filter (w.time < ·.2.2)}
  let mut out := #[]
  for e in w.events do
    if e.kind != "born" || s.coming.isEmpty then continue
    if let (some j,some (_,i,_)) := (e.who,s.coming.find? (·.1 == e.what)) then
      s := {s with coming := s.coming.filter (·.1 != e.what)}
      out := out ++ #[setTie w i j "member" 3,.event {kind := "joined",who := some i,whom := some j,amount := 3}]
      if g.side then out := out.push (.side i e.what)
  let verbs := ["found","invite","enlist","resign","expel","promote"]
  let mut came : List (Id × Id) := []
  for o in w.orders do
    if !verbs.contains o.verb then continue
    let i := o.who
    let isGroup (j : Id) : Bool := (w.thing? j).any fun t => t.parts.isEmpty && t.kind == g.kind
    let mine := ((w.thing? i).map fun t => (t.ties.filterMap fun (j,a,x) => if a == "member" && 0 < x && isGroup j then some j else none)).getD []
    let no : Change := .event {kind := "unable",who := some i,whom := o.target,what := o.verb}
    if o.verb == "found" then
      if o.what == "" || !mine.isEmpty || (w.find? o.what).isSome || s.coming.any (fun (n,j,_) => n == o.what || j == i) || !(w.thing? i).any (holds · g.cost) then out := out.push no
      else
        s := {s with coming := (o.what,i,w.time + 3*w.tick) :: s.coming}
        out := out.push <| .pay (gifts (some i) none g.cost) #[.spawn {name := o.what,kind := g.kind,side := if g.side then o.what else "",stats := g.stats}]
      continue
    let some t := o.target | continue
    if o.verb == "enlist" then
      if !isGroup t then continue
      let places := w.stat t "places"
      let size := (if places ≤ 0 then 0 else (members w t).size) + came.countP (·.2 == t)
      if !mine.isEmpty || came.any (·.1 == i) || (w.stat t "free" ≤ 0 && !s.asked.any fun (a,b,_) => a == t && b == i) || (0 < places && places ≤ size.real)
          || w.stat i "level" < w.stat t "least" then out := out.push no
      else
        s := {s with asked := s.asked.filter fun (a,b,_) => !(a == t && b == i)}
        came := (i,t) :: came
        out := out ++ #[setTie w i t "member" 1,.event {kind := "joined",who := some i,whom := some t,amount := 1}]
        if g.side then out := out.push (.side i (named w t))
    else if o.verb == "resign" then
      if mine.contains t then
        out := out ++ #[setTie w i t "member" 0,.event {kind := "resigned",who := some i,whom := some t}]
        if g.side then out := out.push (.side i "")
    else
      let some h := (if o.what == "" then mine.head? else (w.find? o.what).filter isGroup) | continue
      let (a,b) := (rank w i h,rank w t h)
      if !leads w i h || i == t then out := out.push no
      else if o.verb == "invite" then
        s := {s with asked := (h,t,w.time + g.patience) :: s.asked.filter fun (x,y,_) => !(x == h && y == t)}
        out := out.push (.event {kind := "invited",who := some i,whom := some t,what := named w h})
      else if b ≤ 0 || a ≤ b && i != h then out := out.push no
      else if o.verb == "expel" then
        out := out ++ #[setTie w t h "member" 0,.event {kind := "resigned",who := some t,whom := some h,what := "expelled"}]
        if g.side then out := out.push (.side t "")
      else if o.amount < 1 || (if i == h then 3 else a) < o.amount || o.amount == a && a < 3 then out := out.push no
      else out := out ++ #[setTie w t h "member" o.amount,.event {kind := "promoted",who := some t,whom := some h,amount := o.amount}]
  return (out,s)

/-- What happens to groups of a kind by themselves, each `every` seconds. A group without a leader gets the member whom the others like most, and at equal numbers the higher rank. A group of fewer
than
`least` members ends. If the members like their leader less than `breaks` in the mean, the member with the most friends founds a new group with all who like that one more.
The likings are the tie `axis`. The stat `calm` of the leader is added to the mean. A group of fewer than `merge` members goes into the group of the same kind with room in which it has the most
friends, and at equal numbers into the largest one. Its goods go along. A member that `drops` names, and who does not lead, falls out of the group. -/
structure Unions where
  kind : String := "group"
  every : Float
  least : Nat := 1
  breaks : Float := -1e9
  axis : String := "liking"
  merge : Nat := 0
  drops : Ask := Ask.no Ask.any

def unions (u : Unions) : Rule (List (String × Id × List Id)) := .keep s!"unions {u.kind}" (fun _ => []) fun w s => Id.run do
  let mut out := #[]
  let mut s := s
  for e in w.events do
    if e.kind != "born" || s.isEmpty then continue
    if let (some h,some (_,a,l)) := (e.who,s.find? (·.1 == e.what)) then
      s := s.filter (·.1 != e.what)
      for i in a :: l do
        out := out ++ #[setTie w i h "member" (if i == a then 3 else 1),.event {kind := "joined",who := some i,whom := some h}]
  if !due w u.every then return (out,s)
  let mut ended : List Id := []
  for h in w.heads do
    let some t := w.thing? h | continue
    if t.kind != u.kind || ended.contains h then continue
    let all := members w h
    for (i,r) in all do if r < 3 && u.drops w i then out := out ++ #[setTie w i h "member" 0,.event {kind := "resigned",who := some i,whom := some h,what := "idle"}]
    let all := all.filter fun (i,r) => 3 ≤ r || !u.drops w i
    if 0 < all.size && all.size < u.merge then
      let mut best : Option (Nat × Nat × Id) := none
      for g in w.heads do
        if g == h || ended.contains g || (w.thing? g).all (·.kind != u.kind) then continue
        let they := members w g
        let places := w.stat g "places"
        if they.isEmpty || 0 < places && places < (they.size + all.size).real then continue
        let n := all.foldl (fun n (i,_) => n + they.countP fun (j,_) => 0 < ((w.thing? i).map (·.tie j u.axis)).getD 0) 0
        if best.all fun (a,b,_) => a < n || a == n && b < they.size then best := some (n,they.size,g)
      if let some (_,_,g) := best then
        ended := h :: g :: ended
        for (i,_) in all do
          out := out ++ #[setTie w i h "member" 0,setTie w i g "member" 1,.event {kind := "joined",who := some i,whom := some g,amount := 1}]
          if (w.thing? i).any (·.side == t.name) then out := out.push (.side i (named w g))
        out := out ++ #[.deal (gifts (some h) (some g) t.goods),.remove h,.event {kind := "ended",who := some h,whom := some g,what := t.name}]
        continue
    if all.size < u.least then
      for (i,_) in all do out := out.push (setTie w i h "member" 0)
      out := out ++ #[.remove h,.event {kind := "ended",who := some h,what := t.name}]
      continue
    let like (i j : Id) : Float := ((w.thing? i).map (·.tie j u.axis)).getD 0
    let fame (j : Id) : Float := all.foldl (fun s (i,_) => if i == j then s else s + like i j) 0
    let best (l : Array (Id × Float)) := (l.foldl (init := (none : Option (Float × Float × Id))) fun b (i,r) =>
      let f := fame i; if b.all fun (x,q,_) => x < f || x == f && q < r then some (f,r,i) else b).map (·.2.2)
    match all.find? fun (_,r) => 3 ≤ r with
    | none => if let some i := best all then out := out ++ #[setTie w i h "member" 3,.event {kind := "promoted",who := some i,whom := some h,amount := 3}]
    | some (boss,_) =>
      if all.size < 2*max 1 u.least || u.breaks*(all.size - 1).real ≤ fame boss + w.stat boss "calm"*(all.size - 1).real then continue
      let some rival := best (all.filter (·.1 != boss)) | continue
      let go := all.toList.filterMap fun (i,_) => if i != boss && i != rival && like i boss < like i rival then some i else none
      if go.length + 1 < u.least || all.size - go.length - 1 < u.least then continue
      let name := s!"{t.name} {w.steps}"
      for i in rival :: go do out := out.push (setTie w i h "member" 0)
      s := (name,rival,go) :: s
      out := out ++ #[.spawn {t with name,ties := [],goods := [],start := {}},.event {kind := "split",who := some h,whom := some rival,what := name}]
  return (out,s)

/-! ## Agreements between two -/

/-- An agreement sets the tie `axis` from the one who asks to the other to `there`, and the opposite tie to `back`. With `state` two states agree, and somebody with the right rank acts for each.
`needs` must hold for both, in both directions. Nobody has more than `most` of them. `clears` lists ties that end on both sides, for example a war. To break it costs `broken` of the tie `liking` of
the other one.
`alone` needs no consent of the other, for example for a war, and then `needs` counts for the one who begins. For `truce` seconds after the agreement no agreement with `alone` can start between the
two. -/
structure Pact where
  axis : String
  name : String := axis
  there : Float := 1
  back : Float := there
  state : Bool := false
  needs : World → Id → Id → Bool := fun _ _ _ => true
  most : Nat := 1000000
  clears : List String := []
  broken : Float := 0
  alone : Bool := false
  truce : Float := 0
  does : World → Id → Id → List Change := fun _ _ _ => []

/-- An open proposal: who asks whom, what, what goes along, and until when. -/
structure Bid where
  from_ : Id
  to : Id
  pact : String
  give : Bill
  want : Bill
  ends : Float
  deriving Repr, Inhabited, BEq

/-- Read `peace with 30 coin for 1 deed:port`. Both bills can miss. -/
def Pact.read? (s : String) : Option (String × Bill × Bill) :=
  let (l,want) := match s.splitOn " for " with | [l,r] => (l,bill? r) | _ => (s,some [])
  let (l,give) := match l.splitOn " with " with | [l,r] => (l,bill? r) | _ => (l,some [])
  give.bind fun give => want.map fun want => (l.trimAscii.toString,give,want)

/-- Orders: `propose` with a text such as `peace with 30 coin for 1 deed:port` in `what`. `consent` takes the proposal of `target` with the name `what`, and `decline` refuses it. `withdraw` ends an
agreement.
If both propose the same without goods, they agree. The goods change hands first. If the deal is not possible, there is no agreement. Events: `proposed`, `agreed`, `declined`, `withdrew`. -/
def pacts (l : List Pact) (patience : Float := 60) : Rule (List Bid × List (Id × Id × Float)) := .keep "pacts" (fun _ => ([],[])) fun w (bids,truces) => Id.run do
  let mut bids := if bids.isEmpty then bids else bids.filter (w.time < ·.ends)
  let mut truces := if truces.isEmpty then truces else truces.filter (w.time < ·.2.2)
  let mut out := #[]
  let mut purse := w.things
  for o in w.orders do
    if !["propose","consent","decline","withdraw"].contains o.verb then continue
    let some (name,give,want) := Pact.read? o.what | continue
    let some p := l.find? (·.name == name) | continue
    let some t := o.target | continue
    let sides := if p.state then (stateOf w o.who).bind fun a => ((w.thing? t).bind fun x => if x.parts.isEmpty then some t else w.head? x.side).map (a,·) else some (o.who,t)
    let no : Change := .event {kind := "unable",who := some o.who,whom := some t,what := o.what}
    let some (a,b) := sides | out := out.push no; continue
    if a == b then continue
    let value (i j : Id) : Float := ((w.thing? i).map (·.tie j p.axis)).getD 0
    let bound := value a b == p.there && value b a == p.back
    if o.verb == "withdraw" then
      if !bound && !(value b a == p.there && value a b == p.back) || p.alone then out := out.push no; continue
      out := out ++ #[setTie w a b p.axis 0,setTie w b a p.axis 0,.event {kind := "withdrew",who := some a,whom := some b,what := name}]
      if p.broken != 0 then out := out.push (.tie b a "liking" (-p.broken))
      continue
    if o.verb == "decline" then
      if bids.any fun x => x.from_ == b && x.to == a && x.pact == name then
        bids := bids.filter fun x => !(x.from_ == b && x.to == a && x.pact == name)
        out := out.push (.event {kind := "declined",who := some a,whom := some b,what := name})
      continue
    let count (i : Id) : Nat := ((w.thing? i).map fun x => x.ties.countP fun (_,k,v) => k == p.axis && v != 0).getD 0
    let fits := p.needs w a b && (p.alone || p.needs w b a) && !bound && count a < p.most && count b < p.most && !(p.alone && truces.any fun (i,j,_) => i == a && j == b || i == b && j == a)
    if !fits then out := out.push no; continue
    let other := bids.find? fun x => x.from_ == b && x.to == a && x.pact == name && (o.verb == "consent" || p.there == p.back && x.give.isEmpty && x.want.isEmpty && give.isEmpty && want.isEmpty)
    if p.alone || other.isSome then
      -- `i` asked and `j` agrees.
      let (i,j) := if p.alone then (a,b) else (b,a)
      let (g,h) := match other with | some x => if p.alone then ([],[]) else (x.give,x.want) | none => ([],[])
      let deal := gifts (some i) (some j) g ++ gifts (some j) (some i) h
      let some next := deal? purse deal | out := out.push no; continue
      purse := next
      bids := bids.filter fun x => !(x.pact == name && (x.from_ == a && x.to == b || x.from_ == b && x.to == a))
      let ends := (p.clears.filter (· != p.axis)).toArray.flatMap fun c => #[setTie w i j c 0,setTie w j i c 0]
      if 0 < p.truce then truces := (i,j,w.time + p.truce) :: truces
      out := out.push <| .pay deal <| ends ++ #[setTie w i j p.axis p.there,setTie w j i p.axis p.back,.event {kind := "agreed",who := some i,whom := some j,what := name}] ++ (p.does w i j).toArray
    else if o.verb == "propose" then
      bids := ⟨a,b,name,give,want,w.time + patience⟩ :: bids.filter fun x => !(x.from_ == a && x.to == b && x.pact == name)
      out := out.push (.event {kind := "proposed",who := some a,whom := some b,what := o.what})
    else out := out.push no
  return (out,(bids,truces))

/-- The usual agreements of nations. A league, trade and a marriage end when one of the two attacks, and only a nation without a war against the other one can make them. A league brings peace. A
nation with a lord makes no league and no war but
against its lord, and nobody attacks a friend or an own vassal. `truce` is in seconds. -/
def treaties (truce : Float := 300) (leagues : Nat := 2) (weddings : Nat := 2) : List Pact :=
  let tie (w : World) (i j : Id) (a : String) : Float := ((w.thing? i).map (·.tie j a)).getD 0
  let free (w : World) (i j : Id) : Bool := (w.thing? i).any fun t => t.ties.all fun (k,a,x) => a != "lord" || x ≤ 0 || k == j
  let calm (w : World) (i j : Id) : Bool := 0 ≤ tie w i j "peace"
  let strike (w : World) (i j : Id) : Bool := free w i j && tie w i j "league" ≤ 0 && tie w j i "lord" ≤ 0
  [{axis := "peace",state := true,truce},{axis := "peace",name := "war",there := -1,state := true,alone := true,clears := ["trade","wed"],needs := strike},
    {axis := "league",state := true,most := leagues,broken := 40,needs := fun w i j => calm w i j && free w i i,does := fun w i j => [setTie w i j "peace" 1,setTie w j i "peace" 1]},
    {axis := "trade",state := true,broken := 40,needs := calm},{axis := "wed",state := true,most := weddings,broken := 40,needs := calm},
    {axis := "lord",name := "serve",back := 0,state := true,broken := 40,needs := fun w i j => free w i i && free w j j,does := fun w i j => [setTie w i j "peace" 1,setTie w j i "peace" 1]}]

/-! ## Feelings -/

/-- What a deed changes: after an event `kind` (and `what`, if it is not empty), the one to whom it was done changes the tie `axis` to the one who did it by `amount`. `back` changes the opposite
tie. Others who see it within
`far` meters change their tie by the part `heard`. With `daily` above zero, it counts only so many times for each pair in a time of `day` seconds. With `team`, the things that stand for both sides
feel it too. -/
structure Regard where
  kind : String
  what : String := ""
  axis : String := "liking"
  amount : Float
  back : Float := 0
  far : Float := 0
  heard : Float := 0.5
  daily : Nat := 0
  team : Bool := false

/-- All ties stay between `least` and `most`. In a time of `day` seconds, the deeds of one towards another raise a tie by at most `rise` and lower it by at most `fall` in all. -/
def regards (l : List Regard) (day : Float := 86400) (least : Float := -100) (most : Float := 100) (rise fall : Float := 1e9) : Rule (List (Id × Id × Nat × Float)) :=
  .keep "regards" (fun _ => []) fun w s => Id.run do
  let mut s := if s.isEmpty then s else s.filter (w.time < ·.2.2.2 + day)
  let mut out := #[]
  let feel (i j : Id) (axis : String) (x : Float) : Array Change :=
    let old := ((w.thing? i).map (·.tie j axis)).getD 0
    let d := max least (min most (old + x)) - old
    if d == 0 then #[] else #[.tie i j axis d]
  for e in w.events do
    let (some a,some b) := (e.who,e.whom) | continue
    if a == b then continue
    for (r,k) in l.zipIdx do
      if r.kind != e.kind || (r.what != "" && r.what != e.what) then continue
      let bound := rise < 1e9 || fall < 1e9
      let sum (up : Bool) : Float := s.foldl (init := 0) fun n (x,y,m,_) => match l[m]? with
        | some q => if x == a && y == b && q.axis == r.axis && (0 < q.amount) == up then n + q.amount.abs else n
        | none => n
      let amount := if !bound then r.amount else if 0 < r.amount then max 0 (min r.amount (rise - sum true)) else min 0 (max r.amount (sum false - fall))
      if 0 < r.daily && r.daily ≤ s.countP fun (x,y,n,_) => x == a && y == b && n == k then continue
      if 0 < r.daily || bound then s := (a,b,k,w.time) :: s
      out := out ++ feel b a r.axis amount ++ (if r.back == 0 then #[] else feel a b r.axis r.back)
      if r.team then
        if let (some x,some y) := ((w.thing? a).bind (w.head? ·.side),(w.thing? b).bind (w.head? ·.side)) then
          if x != y then out := out ++ feel y x r.axis r.amount
      if 0 < r.far then
        for j in around w (((w.thing? b).map (·.at_)).getD e.at_) r.far fun j t => j != a && j != b && !t.gone && 0 < t.legs do
          if w.sees j a r.far then out := out ++ feel j a r.axis (r.amount*r.heard)
  return (out,s)

/-- Each tie on an axis goes toward a goal by at most `step` in each `every` seconds. `meets` also makes new ties between things of `who` that are nearer than this, in meters. `all` makes ties
between all things
without a body, for example the opinions of nations. Of more than `keep` ties the weakest one ends. -/
structure Drift where
  axis : String := "liking"
  every : Float
  goal : World → Id → Id → Float
  step : Float
  who : Ask := Ask.any
  meets : Float := 0
  all : Bool := false
  keep : Nat := 1000000

def drifts (name : String) (d : Drift) : Rule Unit := .of s!"drifts {name}" fun w => if !due w d.every then #[] else Id.run do
  let mut out := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    let old := t.ties.filterMap fun (j,a,x) => if a == d.axis then some (j,x) else none
    let more : Array Id := if d.all && t.parts.isEmpty then w.heads.filter (· != i)
        else if 0 < d.meets && !t.parts.isEmpty && d.who w i then around w t.at_ d.meets fun j _ => j != i && d.who w j else #[]
    if old.isEmpty && more.isEmpty then continue
    let list := old ++ (more.toList.filter fun j => !old.any (·.1 == j)).map (·,0)
    let mut count := 0
    let mut weak : Option (Id × Float) := none
    for (j,x) in list do
      let way := if (w.thing? j).isNone then -x else max (-d.step) (min d.step (d.goal w i j - x))
      if way != 0 then out := out.push (.tie i j d.axis way)
      if x + way != 0 then count := count + 1
      if weak.all fun (_,y) => (x + way).abs < y.abs then weak := some (j,x + way)
    if d.keep < count then if let some (j,x) := weak then out := out.push (.tie i j d.axis (-x))
  return out

/-! ## Coming and going -/

/-- People with the meter `mood` who can stay away. In a day, somebody with a mood below `low` goes with the chance `quits`, and others with the chance `life`. The fact `away` is then `yes`.
Friends, by the tie `axis` above zero, lose `grief` of their mood for a full tie of 100. Somebody away comes back with the chance `returns` for each friend who is there and has a mood above `high`.
Somebody with such a mood brings a new one with the chance `invites`, and `comes` new ones come each day by themselves. `next` makes the new thing from the one who invites. `calls` multiplies the
chance to
come back, for example during a feast, and `leaves` is what somebody does who goes, for example to give things to friends. -/
structure Crowd where
  day : Float
  every : Float
  low : Float := 25
  high : Float := 70
  quits : Float := 0.2
  life : Float := 0
  returns : Float := 0.05
  invites : Float := 0
  comes : World → Float := fun _ => 0
  grief : Float := 10
  axis : String := "liking"
  next : World → Option Id → Option Thing := fun _ _ => none
  most : Nat := 1000000
  calls : World → Float := fun _ => 1
  leaves : World → Id → List Change := fun _ _ => []

/-- Somebody is not in the game now. -/
def away (t : Thing) : Bool := t.fact? "away" == some "yes"

/-- The memory holds new people who still need the tie to the one who invited them. -/
def crowd (c : Crowd) : Rule (List (String × Id)) := .keep "crowd" (fun _ => []) fun w s => Id.run do
  let mut out := #[]
  let mut s := s
  if !s.isEmpty then
    for e in w.events do
      if e.kind == "born" then
        if let (some j,some (_,i)) := (e.who,s.find? (·.1 == e.what)) then out := out ++ #[.tie i j c.axis 20,.tie j i c.axis 20]
    s := []
  if !due w c.every then return (out,s)
  let part := c.every/c.day
  let daily (p : Float) : Float := 1 - (1 - min 1 p).pow part
  let mut dice := w.dice "crowd"
  let mut here := 0
  for t in w.things do if !t.gone && (t.meter? "mood").isSome && !away t then here := here + 1
  let mut new : Array (Option Id) := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone then continue
    let some m := t.meter? "mood" | continue
    let friends := t.ties.filter fun (j,a,x) => a == c.axis && 0 < x && (w.thing? j).any fun u => !away u
    if away t then
      let n := friends.countP fun (j,_,_) => (w.thing? j).any fun u => c.high ≤ u.level "mood"
      let (yes,d) := odds dice (1 - (1 - daily (c.returns*c.calls w)).pow n.real)
      dice := d
      if yes then out := out ++ #[.learn i "away" "no",.meter i "mood" (some {m with value := max m.value ((m.least + m.most)/2)}),.event {kind := "returned",who := some i}]
      continue
    let (yes,d) := odds dice (if m.value < c.low then daily c.quits else daily c.life)
    dice := d
    if yes then
      out := out ++ #[.learn i "away" "yes",.event {kind := "quit",who := some i,amount := m.value}] ++ (c.leaves w i).toArray
      for (j,_,x) in friends do out := out.push (.fill j "mood" (-c.grief*x/100))
      continue
    let (yes,d) := if c.high ≤ m.value then odds dice (daily c.invites) else (false,dice)
    dice := d
    if yes then new := new.push (some i)
  let (n,_) := whole dice (c.comes w*part)
  new := new ++ .replicate n none
  for i in new.toList.take (c.most - here) do
    if let some t := c.next w i then
      out := out.push (.spawn t)
      if let some i := i then s := (t.name,i) :: s
  return (out,s)

/-! ## Queues -/

/-- A queue forms a match of `sides` teams. `roles` says how many of each role a team needs, and the role `""` takes everybody. The ratings in the stat `rating` of a match differ by at most
`gap` plus `grows` for each second that the longest one has waited, and by `most`. `fits` must hold for each pair in both directions, for example for the delay of a line. -/
structure Queue where
  name : String
  sides : Nat := 2
  roles : List (String × Nat) := [("",1)]
  gap : Float := 50
  grows : Float := 1
  most : Float := 1000
  fits : World → Id → Id → Bool := fun _ _ _ => true
  does : World → List (List Id) → List Change := fun _ _ => []

/-- The teams for the one who has waited longest: the nearest ratings first, and the strongest member goes to the team with the lowest sum. -/
def Queue.form (q : Queue) (w : World) (first : Id × String × Float) (wait : List (Id × String × Float)) : Option (List (List Id)) := Id.run do
  let rating (i : Id) := w.stat i "rating"
  let (i,role,since) := first
  let gap := min q.most (q.gap + (w.time - since)*q.grows)
  let near := (wait.filter fun (j,_,_) => j != i && (rating j - rating i).abs ≤ gap).mergeSort fun a b => (rating a.1 - rating i).abs ≤ (rating b.1 - rating i).abs
  let mut need := q.roles.map fun (r,n) => (r,n*q.sides)
  let mut taken : List (Id × String) := []
  for (j,r,_) in (i,role,since) :: near do
    if !taken.all fun (k,_) => q.fits w j k && q.fits w k j && (rating j - rating k).abs ≤ gap then continue
    let slot := (need.find? fun (x,n) => x == r && 0 < n).orElse fun _ => need.find? fun (x,n) => x == "" && 0 < n
    let some (x,_) := slot | continue
    need := need.map fun (y,n) => if y == x then (y,n-1) else (y,n)
    taken := (j,x) :: taken
  if need.any (0 < ·.2) then return none
  let mut teams : Array (List Id × Float) := .replicate q.sides ([],0)
  for (r,n) in q.roles do
    let mut count : Array Nat := .replicate q.sides 0
    for (j,_) in (taken.filter (·.2 == r)).mergeSort fun a b => rating b.1 ≤ rating a.1 do
      let mut best : Option Nat := none
      for k in [0:q.sides] do if count.getD k 0 < n && best.all fun b => (teams.getD k ([],0)).2 < (teams.getD b ([],0)).2 then best := some k
      if let some k := best then
        count := count.modify k (·+1)
        teams := teams.modify k fun (l,x) => (j :: l,x + rating j)
  return some (teams.toList.map (·.1))

/-- The order `queue` with the name in `what`, or with `name:role`, waits for a match. `unqueue` ends the wait. Each member of a match gets the facts `match` and `team`. -/
def queues (l : List Queue) : Rule (List (String × Id × String × Float)) := .keep "queues" (fun _ => []) fun w s => Id.run do
  let mut s := s
  let mut out := #[]
  let mut fresh := due w 1
  for o in w.orders do
    if o.verb == "unqueue" then s := s.filter (·.2.1 != o.who)
    else if o.verb == "queue" then
      let (name,role) := match o.what.splitOn ":" with | [a,b] => (a,b) | _ => (o.what,"")
      if (l.any fun q => q.name == name && q.roles.any fun (r,_) => r == role || r == "") && !s.any (·.2.1 == o.who) then
        s := s ++ [(name,o.who,role,w.time)]
        fresh := true
      else out := out.push (.event {kind := "unable",who := some o.who,what := o.what})
  if !fresh || s.isEmpty then return (out,s)
  s := s.filter fun (_,i,_) => (w.thing? i).isSome
  for q in l do
    let wait := s.filterMap fun (n,x) => if n == q.name then some x else none
    let mut left := wait
    for x in wait do
      if !left.any (·.1 == x.1) then continue
      let some teams := q.form w x left | continue
      let all := teams.flatten
      left := left.filter fun y => !all.contains y.1
      s := s.filter fun (_,i,_) => !all.contains i
      for (team,k) in teams.zipIdx do
        for i in team do out := out ++ #[.learn i "match" s!"{q.name}:{w.steps}:{x.1}",.learn i "team" (toString k)]
      out := out.push (.event {kind := "matched",who := some x.1,what := q.name,amount := all.length.real}) ++ (q.does w teams).toArray
  return (out,s)

end Gamelib.World.Rules.People
