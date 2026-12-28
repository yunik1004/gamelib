import Gamelib.Simulation.Pitch.Check
import Gamelib.Simulation.PointMatch
import Gamelib.Simulation.Rating

/-! The view of a manager: quick matches from ratings only, and a season of a league with squads, fatigue and transfers.

`Match.quick` uses the same rules, ratings and chances as a full match, but no field. It moves the ball through a list of actions, so it is less exact. After a fit, it is 30 to 410 times faster in the seven sports of the tests.
The two kinds of match give other rates for the same ratings. So fit the quick match to your rules with `Match.calibrate`, and read the difference that remains with `Match.gap`. `League.season` accepts both kinds. -/

namespace Gamelib.Pitch
open Lab

/-- The result of a match for a table. -/
structure FinalScore where
  one : Nat
  two : Nat
  winner : Option Bool
  deriving Repr, DecidableEq, Inhabited

def Match.Report.result (r : Match.Report) : FinalScore := ⟨r.one.score,r.two.score,r.winner⟩

/-- How a quick match reads the rules. One action takes `beat` tenths of a tick. `sharp` multiplies the difference between the ratings of both teams for each slot, in thousandths. -/
structure Quick where
  beat : Nat := 200
  sharp : Nat := 1000
  deriving Repr, DecidableEq, Inhabited

/-- Move the ratings of a player away from those of the opponent in the same slot, around the mean of both. -/
def Pro.apart (p q : Pro) (sharp : Nat) : Pro :=
  let f (a b : Nat) : Nat := (between 0 100 (((a+b : Nat) : Int)*1000+((a : Int)-b)*sharp+1000 |>.tdiv 2000)).toNat
  {p with pass := f p.pass q.pass,shoot := f p.shoot q.shoot,touch := f p.touch q.touch,tackle := f p.tackle q.tackle,keep := f p.keep q.keep}

/-- Play a match from ratings only. Powers, shapes across the field and tactics do not count, except the wish to shoot. -/
def Match.quick (g : Match) (dice : Dice) (q : Quick := {}) (opener : Bool := true) (limit : Nat := 60000) : FinalScore := Id.run do
  let r := g.rules
  let f := r.field
  let beat := max 1 q.beat
  let squad (first : Bool) : Array Pro := (g.team first).squad.extract 0 r.team |>.map fun p => if first then r.home p else p
  let (us,them) := (squad true,squad false)
  let apart (a b : Array Pro) : Array Pro := if q.sharp = 1000 then a else a.mapIdx fun i p => p.apart (b[i]?.getD p) q.sharp
  let (us,them) := (apart us them,apart them us)
  let mut dice := dice
  let mut side := opener
  let mut x : Int := -f.long/2
  let mut one := 0
  let mut two := 0
  let mut races : Array (Nat × Nat) := .replicate r.races.length (0,0)
  let mut winner : Option Bool := none
  let total := r.timer.periods*r.timer.length
  let mut time := 0
  let mut tick := 0
  let mut set := true
  for _ in [0:limit] do
    if winner.isSome || (0 < total && total ≤ tick) || r.team = 0 then break
    time := time+beat
    tick := time/10
    let tired (p : Pro) : Nat := p.fresh-min 500 (tick*(150-min 100 p.lungs)/200*1000/(100000+total))
    let (a,d1) := dice.roll r.team
    let (b,d2) := d1.roll r.team
    let (press,d3) := d2.roll 1000
    let (luck,d4) := d3.roll 1000
    dice := d4
    let a := if r.keeper && a = 0 then 1 else a
    let foes := if side then them else us
    let me := if side then us[a]! else them[a]!
    let foe := foes[b]!
    let mut points := 0
    if f.net.isSome then
      -- One exchange: a shot, and an answer or a point.
      let good := min 1000 (r.odds.shot {who := me,far := f.long/2,energy := tired me,speed := r.kick.shot,set})
      let (back,d) := dice.roll 1000
      dice := d
      set := false
      if good ≤ luck then
        side := !side
        points := 1
      else if min 1000 (r.odds.control {who := foe,far := foe.reach/2,energy := tired foe,speed := r.kick.shot*(300+press*6/10)/1000,air := true}) ≤ back then points := 1
      else side := !side
    else
      let keeper : Option Man := if r.keeper then some {first := !side,who := 0,slot := 0,pro := foes[0]!,at_ := ⟨f.long-1000,0⟩} else none
      let from_ (x : Int) (press : Nat) (set : Bool) : Nat × Nat := f.goals.foldl (init := (0,0)) fun best q =>
        let v := (r.look me ⟨x,f.wide*luck/2000⟩ press (tired me) 0 1000 set q keeper).1
        if best.1 < v then (v,r.value (((f.long : Int)-q.inside-x).toNat)*q.worth) else best
      let look := from_ x press set
      -- A good side does not waste the ball from far away if one more pass gives a better shot.
      let wait : Nat :=
        if look.1 = 0 then 0 else
        let far := r.kick.reach/4
        (from_ (min (f.long-1000) (x+(far : Int)*7/10)) 500 false).1*min 1000 (r.odds.pass {who := me,far,press,energy := tired me,air := r.kick.roll.isNone,set})*8/10000
      let goal := f.goals.any fun q => match q.frame with | .zone d => (f.long : Int)-d ≤ x | _ => false
      let (hit,d) := dice.roll 1000
      dice := d
      if goal then points := r.value 0
      else if max wait (r.ground ⟨x,0⟩) < look.1*(g.team side).coach.tactic.shoot/1000 then
        if hit < look.1/max 1 look.2 then points := look.2
        else
          side := !side
          x := max (-f.long) (-x)
      else
        let (way,d) := dice.roll (r.kick.reach/2+1)
        dice := d
        let c : Case := {who := me,far := way,press,energy := tired me,air := r.kick.roll.isNone,set}
        let lose := (r.odds.tackle {who := foe,foe := some me,energy := tired foe})*press/1000
        let cut := (r.odds.cut {who := foe,energy := tired foe,speed := (r.kick.roll).getD 1000})*press/1500
        let good := min 1000 (r.odds.pass c)*(1000-min 1000 lose)/1000*(1000-min 1000 cut)/1000
        if hit < good then x := min (f.long-1000) (x+(way : Int)*7/10)
        else
          side := !side
          x := -x
      set := false
    if 0 < points then
      if side then one := one+points else two := two+points
      let mut gain := points
      for h : i in [0:r.races.length] do
        let (a,b) := races[i]!
        let (a,b) := if side then (a+gain,b) else (a,b+gain)
        if (if side then r.races[i].wins a b else r.races[i].wins b a) then
          gain := 1
          races := races.set! i (if i+1 = r.races.length then (a,b) else (0,0))
          if i+1 = r.races.length then winner := some side
        else
          races := races.set! i (a,b)
          break
      side := !side
      set := true
      x := if f.goals.any (fun q => q.frame matches .hoop _) then -f.long else 0
  let last := winner <|> if one = two then none else some (decide (two < one))
  if last.isNone && !r.timer.ties.isEmpty then
    let (n,_) := dice.roll 2
    return ⟨one,two,some (n = 0)⟩
  return ⟨one,two,last⟩

/-! ## The quick match against the full match -/

/-- The first team with all ratings moved by `by_`. -/
def Match.lift (g : Match) (by_ : Int) : Match := {g with one := g.one.better by_}

/-- The share of wins of the first side, with half a win for a draw, the mean points of both sides and the share of draws. -/
structure Outcome where
  rate : Rat
  points : Rat
  drawn : Rat
  deriving Repr, DecidableEq, Inhabited

def Outcome.of (l : List FinalScore) : Outcome :=
  let n : Rat := (max 1 l.length : Nat)
  let drawn := l.countP (·.winner.isNone)
  {rate := ((l.countP (·.winner == some true) : Nat)+(drawn : Rat)/2)/n,points := ((l.map fun x => x.one+x.two).sum : Nat)/n,drawn := (drawn : Nat)/n}

def Match.fulls (g : Match) (runs : Nat) (first : Nat := 0) : List FinalScore := (g.trial runs first).map (·.result)
def Match.quicks (g : Match) (q : Quick) (runs : Nat) (first : Nat := 0) (tasks : Nat := 8) : List FinalScore :=
  sweep runs (fun k => g.copy.quick (.ofSeed (first+k)) q (k%2 = 0)) tasks

/-- Fit a quick match to full matches of the same rules. Give two even teams. For each number in `lifts`, the first team gets this many rating points more and plays `runs` full matches.
First `beat` follows the mean points, if the clock ends the match. Then `sharp` follows the mean share of wins, up to 4000. A fit holds for these rules, tactics and roles only. Read `Match.gap` on other seeds. -/
def Match.calibrate (g : Match) (lifts : List Int := [5,10,20]) (runs : Nat := 200) (first : Nat := 700000) (quicks : Nat := 400) : Quick := Id.run do
  let games := lifts.zipIdx.map fun (n,i) => (g.lift n,first+i*(runs+quicks))
  let full := games.map fun (g,k) => Outcome.of (g.fulls runs k)
  let guess (q : Quick) := games.map fun (g,k) => Outcome.of (g.quicks q quicks k)
  let points (l : List Outcome) : Rat := (l.map (·.points)).sum
  let rates (l : List Outcome) : Rat := (l.map (·.rate)).sum
  -- Twice as many actions give about twice as many points.
  let pace (q : Quick) : Quick := let x := points full; if g.rules.timer.length = 0 || x = 0 then q else {q with beat := between 5 5000 ((q.beat : Rat)*points (guess q)/x).floor |>.toNat}
  let mut q := pace (pace {})
  let enough (n : Nat) := rates full ≤ rates (guess {q with sharp := n})
  let mut high := 500
  for _ in [0:3] do if !enough high then high := 2*high
  let mut low := if high = 500 then 0 else high/2
  for _ in [0:5] do
    let m := (low+high)/2
    if enough m then high := m else low := m
  return pace {q with sharp := high}

/-- A full and a quick trial of the same match. `noise` is about twice the standard error of the difference between the two rates, so a smaller difference says nothing. -/
structure Gap where
  full : Outcome
  quick : Outcome
  noise : Rat
  deriving Repr, DecidableEq, Inhabited

/-- The share of wins that the quick match gives too much. -/
def Gap.rate (x : Gap) : Rat := x.quick.rate-x.full.rate
/-- The difference lies within `limit` and the noise. Many runs make this test strict. -/
def Gap.within (x : Gap) (limit : Rat := 1/20) : Bool := x.rate.abs ≤ limit+x.noise

/-- Compare quick with full matches on seeds that the fit did not use. Give the real pairs of a league, because the fit reads no tactics and no powers. -/
def Match.gap (g : Match) (q : Quick) (runs : Nat := 200) (first : Nat := 800000) (quicks : Nat := 2000) : Gap :=
  {full := .of (g.fulls runs first),quick := .of (g.quicks q quicks first),noise := (root (1000000/max 1 runs+1000000/max 1 quicks)+1 : Nat)/1000}

/-! ## A league -/

/-- A club. `money` pays for transfers. -/
structure Club where
  team : Team
  money : Nat := 0
  deriving Inhabited

/-- The rules of a league. Clubs play each other `legs` times, and the home side changes. A match costs each player on the field `tire` thousandths of energy, and each round gives back `rest`.
After the rounds in `window`, each club can buy one player from the market. `price` gives the price of a player, and the club gets half of the price of the player who leaves. -/
structure League where
  rules : Rules
  win : Nat := 3
  draw : Nat := 1
  legs : Nat := 2
  tire : Nat := 250
  rest : Nat := 180
  window : List Nat := []
  price : Pro → Nat := fun p => p.pass+p.shoot+p.touch+p.tackle+p.keep

/-- The pairs of each round, by the circle method. With an odd number, one club rests in each round. The first number of a pair plays at home. -/
def fixtures (clubs : Nat) : List (List (Nat × Nat)) :=
  let n := clubs+clubs%2
  (List.range (n-1)).map fun k => ((List.range (n/2)).map fun i =>
    let at_ (j : Nat) := if j = 0 then 0 else (j-1+k)%(n-1)+1
    let (a,b) := (at_ i,at_ (n-1-i))
    if (i+k)%2 = 0 then (a,b) else (b,a)).filter fun (a,b) => a < clubs && b < clubs

/-- What a manager reads at the end. `rows` holds the place of each club in each round for `PointMatch`: zero is a win, one a draw and two a loss or no match. -/
structure SeasonReport where
  points : List Nat
  scored : List Nat
  lost : List Nat
  champion : Nat
  /-- The rounds after which nobody could catch the champion on points any more. -/
  settled : Nat
  rows : List PointMatch.Row
  results : List ((Nat × Nat) × FinalScore)
  spent : List Nat
  ratings : List Int
  clubs : Array Club
  deriving Inhabited

/-- The sum of the ratings of a player. -/
def Pro.worth (p : Pro) : Nat := p.pass+p.shoot+p.touch+p.tackle+p.keep

/-- Choose the team for a match: for each slot the best fresh player with the role of this slot in `roles`, and without one the best player who is left. -/
def lineup (roles : List String) (squad : Array Pro) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for role in roles do
    let score (p : Pro) : Nat := (p.worth+1)*p.fresh+(if p.role = role then 1000000 else 0)
    let best := (List.range squad.size).foldl (init := (none : Option (Nat × Nat))) fun b i =>
      if out.contains i then b else let s := score squad[i]!; if b.all (·.2 < s) then some (i,s) else b
    if let some (i,_) := best then out := out.push i
  return out

namespace League
variable (l : League)

def table (rounds : Nat) : PointMatch := {places := [l.win,l.draw,0],rounds}

/-- Play a season. `play` is a full or a quick match. The first players of each squad at the start set the roles of the slots. -/
def season (clubs : Array Club) (market : Array Pro) (play : Match → Dice → FinalScore) (seed : Nat) : SeasonReport := Id.run do
  let n := clubs.size
  let roles := clubs.map fun c => (c.team.squad.toList.take l.rules.team).map (·.role)
  let legs := (List.range l.legs).flatMap fun k => (fixtures n).map fun r => if k%2 = 0 then r else r.map fun (a,b) => (b,a)
  let table := l.table legs.length
  let mut clubs := clubs
  let mut market := market
  let mut dice := Dice.ofSeed seed
  let mut rows : List PointMatch.Row := []
  let mut results : Array ((Nat × Nat) × FinalScore) := #[]
  let mut scored : Array Nat := .replicate n 0
  let mut lost : Array Nat := .replicate n 0
  let mut spent : Array Nat := .replicate n 0
  let mut ratings : Array Int := .replicate n 1500
  for (round,k) in legs.zipIdx do
    let mut row : Array Nat := .replicate n 2
    let mut played : Array (List Nat) := .replicate n []
    for (a,b) in round do
      let side (i : Nat) : Team × List Nat :=
        let c := clubs[i]!
        let ix := lineup roles[i]! c.team.squad
        let rest := (List.range c.team.squad.size).filter (!ix.contains ·)
        ({c.team with squad := (ix ++ rest.toArray).map (c.team.squad[·]!)},ix.toList)
      let (one,p) := side a
      let (two,q) := side b
      let (s,d) := dice.roll (2^53)
      dice := d
      let x := play ⟨l.rules,one,two⟩ (.ofSeed s)
      results := results.push ((a,b),x)
      played := (played.set! a p).set! b q
      scored := (scored.modify a (·+x.one)).modify b (·+x.two)
      lost := (lost.modify a (·+x.two)).modify b (·+x.one)
      row := match x.winner with | some true => row.set! a 0 | some false => row.set! b 0 | none => (row.set! a 1).set! b 1
      let (u,v) := ({} : Rating.Rule).after ratings[a]! ratings[b]! x.winner k
      ratings := (ratings.set! a u).set! b v
    rows := rows ++ [row.toList]
    clubs := clubs.mapIdx fun i c => {c with team := {c.team with squad := c.team.squad.mapIdx fun j p => {p with fresh := min 1000 (p.fresh+l.rest-(if played[i]!.contains j then l.tire else 0))}}}
    if l.window.contains (k+1) then
      -- The last club buys first.
      for i in (List.range n).mergeSort fun a b => table.total rows a ≤ table.total rows b do
        let c := clubs[i]!
        let best := (List.range c.team.squad.size).foldl (init := (none : Option (Nat × Nat × Nat))) fun b j =>
          let old := c.team.squad[j]!
          (List.range market.size).foldl (init := b) fun b m =>
            let new := market[m]!
            let more := new.worth-old.worth
            if new.role = old.role && l.price new ≤ c.money+l.price old/2 && 0 < more && b.all (·.2.2 < more) then some (j,m,more) else b
        if let some (j,m,_) := best then
          let old := c.team.squad[j]!
          let new := market[m]!
          spent := spent.modify i (·+l.price new)
          clubs := clubs.set! i {c with money := c.money+l.price old/2-l.price new,team := {c.team with squad := c.team.squad.set! j new}}
          market := market.set! m old
  let points := (List.range n).map (table.total rows)
  let order (a b : Nat) : Bool :=
    let key (i : Nat) : Int × Nat := ((scored[i]! : Int)-lost[i]!,scored[i]!)
    points[a]! > points[b]! || (points[a]! = points[b]! && (key a).1 > (key b).1) || (points[a]! = points[b]! && (key a).1 = (key b).1 && (key a).2 ≥ (key b).2)
  let champion := (((List.range n).mergeSort order).head?).getD 0
  let settled := ((List.range (rows.length+1)).find? fun k => table.settled n (rows.take k) champion).getD rows.length
  return {points,scored := scored.toList,lost := lost.toList,champion,settled,rows,results := results.toList,spent := spent.toList,ratings := ratings.toList,clubs}

/-- Play many seasons and count the titles of each club. -/
def titles (clubs : Array Club) (market : Array Pro) (play : Match → Dice → FinalScore) (seasons : Nat) (first : Nat := 0) : List Nat :=
  let all := sweep seasons fun k => (l.season clubs market play (first+k)).champion
  (List.range clubs.size).map fun i => all.count i

end League
end Gamelib.Pitch
