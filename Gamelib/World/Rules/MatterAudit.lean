import Gamelib.Space.Placement
import Gamelib.Verification.Balance.Lab
import Gamelib.World.Rules.MatterCounts
import Gamelib.World.Rules.MatterTerrain

/-! Questions of a designer about stations, teams and belts: what is the most that any team can make, which station holds the others back, how to split the work, which score deserves a star, where a
belt can go, and whether a seed holds enough for the goal. This file has no rule. Some answers are exact limits, and others come from runs of the caller. -/

namespace Gamelib.World.Matter
open Blockout (Vec)

/-! ## Upper limits -/

/-- One unit of each good needs `uses` of something, in the order of the goods. All units together need at most `cap`. -/
structure Limit where
  name : String
  cap : Nat
  uses : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- The sum of the products of two lists. Extra entries of the longer list do not count. -/
def dot : List Nat → List Nat → Nat
  | u :: us,n :: ns => u*n + dot us ns
  | _,_ => 0

def Limit.holds (l : Limit) (counts : List Nat) : Bool := dot l.uses counts ≤ l.cap
/-- What is left after `n` units of the first good. -/
def Limit.after (l : Limit) (n : Nat) : Limit := {l with cap := l.cap - l.uses.headD 0*n,uses := l.uses.tail}

/-- The greatest worth of all numbers of units that respect every limit. Each good has a worth and a greatest number. The search tries all numbers, so use it for up to about five goods. -/
def mostWithin : List (Nat × Nat) → List Limit → Nat
  | [],_ => 0
  | (value,top) :: rest,limits => ((List.range (top+1)).map fun n =>
      if limits.all fun l => l.uses.headD 0*n ≤ l.cap then value*n + mostWithin rest (limits.map (·.after n)) else 0).max?.getD 0

private theorem holds_cons {l : Limit} {n : Nat} {ns : List Nat} (h : l.holds (n :: ns) = true) :
    l.uses.headD 0*n ≤ l.cap ∧ (l.after n).holds ns = true := by
  unfold Limit.holds Limit.after at *
  cases e : l.uses with
  | nil => simp [dot]
  | cons u us =>
    simp only [e,dot,decide_eq_true_eq] at h
    exact ⟨by simp only [List.headD_cons]; omega,decide_eq_true (by simp only [List.headD_cons,List.tail_cons]; omega)⟩

/-- No numbers of units within the limits are worth more than `mostWithin`. This holds for all plans of all teams, if the limits are right. -/
theorem mostWithin_sound (goods : List (Nat × Nat)) (limits : List Limit) (counts : List Nat) (size : counts.length = goods.length)
    (top : ∀ p ∈ goods.zip counts, p.2 ≤ p.1.2) (ok : ∀ l ∈ limits, l.holds counts = true) :
    dot (goods.map (·.1)) counts ≤ mostWithin goods limits := by
  induction goods generalizing limits counts with
  | nil => simp [dot]
  | cons d rest ih =>
    obtain ⟨value,cap⟩ := d
    cases counts with
    | nil => simp at size
    | cons n ns =>
      have small : n ≤ cap := top ((value,cap),n) (by simp)
      have all_ : (limits.all fun l => l.uses.headD 0*n ≤ l.cap) = true := by
        simp only [List.all_eq_true,decide_eq_true_eq]
        exact fun l h => (holds_cons (ok l h)).1
      have tail := ih (limits.map (·.after n)) ns (by simpa using size) (fun p h => top p (by simp [h])) (by
        intro l h
        obtain ⟨m,mem,rfl⟩ := List.mem_map.mp h
        exact (holds_cons (ok m mem)).2)
      simp only [mostWithin,List.map_cons,dot]
      refine Nat.le_trans (Nat.add_le_add_left tail _) ?_
      have mem : value*n + mostWithin rest (limits.map (·.after n)) ∈ (List.range (cap+1)).map fun n =>
          if limits.all fun l => l.uses.headD 0*n ≤ l.cap then value*n + mostWithin rest (limits.map (·.after n)) else 0 :=
        List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),by rw [ite_eq_left all_]⟩
      exact List.le_max?_getD_of_mem mem

/-- The seconds of work at each kind of station for one unit of a good, with all steps before it. Goods without a recipe cost nothing. The first recipe of a good counts. -/
def workFor (recipes : List Craft) (good : String) : (fuel : Nat := 12) → List (String × Bool × Float)
  | 0 => []
  | fuel+1 => match recipes.find? fun r => r.gives.any (·.1 == good) with
    | none => []
    | some r =>
      let n : Nat := ((r.gives.find? fun (g : String × Nat) => g.1 == good).map fun (g : String × Nat) => g.2).getD 1
      let one := 1/(max 1 n).real
      (r.at_,r.alone,r.seconds*one) :: r.takes.flatMap fun (g,n) => (workFor recipes g fuel).map fun (s,a,x) => (s,a,x*n.real*one)

/-- Limits in milliseconds for the numbers of `goods` that a team of `hands` makes in some seconds: each kind of station, and the hands for recipes that need them. `stations` gives the number of
stations for each name in `at_`, as the sum of their speeds. Ways, goods that lie there at the start and several recipes for one good do not count. -/
def limitsOf (recipes : List Craft) (stations : List (String × Float)) (hands : Nat) (seconds : Float) (goods : List String) : List Limit :=
  let works := goods.map (workFor recipes ·)
  let sum (l : List (String × Bool × Float)) (p : String × Bool × Float → Bool) : Nat := whole (1000*(l.filter p).foldl (fun s (_,_,x) => s + x) 0)
  {name := "hands",cap := hands*whole (1000*seconds),uses := works.map fun l => sum l fun (_,alone,_) => !alone} ::
    stations.map fun (s,n) => {name := s,cap := whole (1000*n*seconds),uses := works.map fun l => sum l fun (at_,_,_) => at_ == s}

/-- What each limit costs: the worth of the best plan without this limit minus the worth with all of them. Zero means that another one is as strict. -/
def reliefOf (goods : List (Nat × Nat)) (limits : List Limit) : List (String × Nat) :=
  let now := mostWithin goods limits
  limits.map fun l => (l.name,mostWithin goods (limits.filter (·.name != l.name)) - now)

/-! ## Questions to runs -/

/-- Units or events for each second: the sum of the amounts, or the number without an amount, of the events that `counts` accepts after the time `from_`. -/
def rateOf (log : Array (Float × Event)) (seconds : Float) (counts : Event → Bool) (from_ : Float := 0) : Float :=
  (log.foldl (fun s (t,e) => if from_ ≤ t && counts e then s + (if e.amount == 0 then 1 else e.amount) else s) 0)/max 1e-9 (seconds - from_)

/-- All things with a stat get it times a factor, for example twice as fast ovens. -/
def quicker (stat : String) (times : Float) (w : World) : World :=
  {w with things := w.things.map fun t => {t with stats := t.stats.map fun (k,x) => (k,if k == stat then x*times else x)}}

/-- What each change of a world adds to a score, the best one first. The first stat with a gain above zero is the bottleneck. If all gains are zero, two things hold the line back together. -/
def gainsOf (score : World → Rat) (w : World) (changes : List (String × (World → World))) : List (String × Rat) :=
  let base := score w
  (Lab.parallel changes fun (n,f) => (n,score (f w) - base)).mergeSort fun a b => b.2 ≤ a.2

/-- All ways to give each role to one worker so that each worker has a role. Ways that differ only in the order of the workers count once. -/
def splits (roles : List String) (workers : Nat) : List (List (List String)) :=
  let add (out : List (List (List String))) (x : String) : List (List (List String)) := out.flatMap fun teams =>
    (List.range teams.length).map (fun i => teams.modify i (· ++ [x])) ++ if teams.length < workers then [teams ++ [[x]]] else []
  (roles.foldl add [[]]).filter (·.length = workers)

/-- Give the roles to the things with the stat `helper`, one list after the other, as the fact `roles` that `helpers` reads. -/
def withRoles (l : List (List String)) (w : World) : World := Id.run do
  let mut left := l
  let mut things := w.things
  for h : i in [0:w.things.size] do
    if 0 < w.things[i].base "helper" then if let x :: rest := left then
      left := rest
      things := things.modify i fun t => {t with facts := ("roles",", ".intercalate x) :: t.facts.filter (·.1 != "roles")}
  return {w with things}

/-- The best fixed split of the roles with its mean score. `score` plays a world with a seed. A first pass with few games keeps the best `keep` splits, and `games` other seeds decide.
Compare it with the
score without roles: if the split is better, the team needs no talk after the first minute. -/
def bestSplit (score : World → Nat → Rat) (w : World) (roles : List String) (workers games : Nat) (keep : Nat := 5) : List (List String) × Rat :=
  let rank (l : List (List (List String))) (n first : Nat) :=
    (Lab.parallel l fun s => (s,((List.range n).map fun k => score (withRoles s w) (first+k)).sum/(max 1 n : Nat))).mergeSort fun a b => b.2 ≤ a.2
  (rank (((rank (splits roles workers) (max 1 (games/4)) games).take keep).map (·.1)) games 0).headD ([],0)

/-- Sizes of a team at which the last worker adds less than the part `least` of the score of one worker. `scores` starts with one worker. -/
def useless (scores : List Rat) (least : Rat) : List Nat :=
  ((scores.zip (scores.drop 1)).zipIdx.filter fun ((a,b),_) => b ≤ a || b - a < least*scores.headD 0).map (·.2+2)

/-- For each list of scores the multiple of `step` that the nearest number to `share` of 100 games reaches: the first star for the first team, and so on. -/
def fitStars (rows : List (List Int × Nat)) (step : Nat := 5) : List Nat := rows.map fun (l,share) =>
  let step := max 1 step
  let scores := l.map (·.toNat)
  let off (n : Nat) : Nat := let won := 100*scores.countP (n ≤ ·); max won (share*l.length) - min won (share*l.length)
  ((List.range (scores.foldl max 0/step+2)).map (step*·)).foldl (fun best n => if off n ≤ off best then n else best) 0

/-- Put `labor` into a line of jobs with the labor that each one still needs. The first job gets it first. The answer holds the finished jobs, the rest of the line and the labor that nobody used. -/
def workOff {A : Type} : Nat → List (A × Nat) → List A × List (A × Nat) × Nat
  | labor,[] => ([],[],labor)
  | labor,(a,n) :: l => if n ≤ labor then let (done,rest,left) := workOff (labor-n) l; (a :: done,rest,left) else ([],(a,n-labor) :: l,0)
/-- No labor is lost or made: the labor before is the labor that is left and the work that is gone. -/
theorem workOff_balance {A : Type} (labor : Nat) (l : List (A × Nat)) :
    (workOff labor l).2.2+(l.map (·.2)).sum = labor+((workOff labor l).2.1.map (·.2)).sum := by
  induction l generalizing labor with
  | nil => simp [workOff]
  | cons x l ih =>
    obtain ⟨a,n⟩ := x
    have rest := ih (labor-n)
    unfold workOff
    generalize workOff (labor-n) l = r at rest ⊢
    obtain ⟨x,y,z⟩ := r
    split <;> simp_all <;> omega

/-! ## Belts on a grid -/

/-- The middle of a cell of `Placement`, where the second axis points south. -/
def spotOf (at_ : Vec) (cell : Float) (c : Placement.Cell) : Vec := at_ + ⟨(Float.ofInt c.1 + 0.5)*cell,-(Float.ofInt c.2 + 0.5)*cell,0⟩

/-- The things of a belt along cells, for example from `Placement.trail` or `Placement.route?`. The first one gets the number `first`.
Each passes its goods to the next one, and the last one to `to`. The
first axis of a belt points along it, so `belt` can move loose things too. -/
def beltOf (first to : Id) (path : List (Placement.Cell × Nat)) (belt : Thing) (at_ : Vec) (cell : Float) : Array Thing :=
  path.toArray.mapIdx fun k (c,h) =>
    {belt with name := s!"{belt.name} {first+k}",frame := upright (spotOf at_ cell c) (-90*h.real),ties := belt.ties ++ [(if k+1 = path.length then to else first+k+1,"flow",1)]}

/-- Lay a belt from the thing `i` to the thing `j` around all fixed bodies, at the height of `at_`. The answer is the world with the belt and with the tie `flow` of `i`.
It crosses no other belt, so an
earlier one can close the way. `most` limits the search. -/
def layBelt? (w : World) (i j : Id) (belt : Thing) (at_ : Vec) (cell : Float) (most : Nat := 2000) : Option World := do
  let a ← w.thing? i
  let b ← w.thing? j
  let spot (p : Vec) : Placement.Cell := (((p.x-at_.x)/cell).floor.toInt64.toInt,(-(p.y-at_.y)/cell).floor.toInt64.toInt)
  let solid := w.things.filter fun t => !t.gone && t.solid && t.mass ≤ 0 && !t.parts.isEmpty && at_.z < t.at_.z + edge t ⟨0,0,1⟩ - 0.02 && t.at_.z - edge t ⟨0,0,-1⟩ < at_.z + cell/2
  let inside (t : Thing) (c : Placement.Cell) : Bool := let d := spotOf at_ cell c - t.at_
    d.x.abs < edge t ⟨1,0,0⟩ + 0.49*cell && d.y.abs < edge t ⟨0,1,0⟩ + 0.49*cell
  let free (c : Placement.Cell) : Bool := !solid.any (inside · c)
  -- All free cells beside a thing, with the heading into it.
  let gates (t : Thing) : List (Placement.Cell × Nat) :=
    let n := whole ((edge t ⟨1,0,0⟩ + edge t ⟨0,1,0⟩)/cell) + 2
    (Placement.box (2*n+1) (2*n+1) ((spot t.at_).1-n,(spot t.at_).2-n)).flatMap fun c => if !free c then [] else
      (List.range 4).filterMap fun h => if inside t (Placement.ahead c h) then some (c,h) else none
  let found := (gates a).flatMap fun (s,_) => (gates b).filterMap fun (e,h) => if 6 + Placement.steps (spot a.at_) (spot b.at_) < Placement.steps s e then none else some (s,e,h)
  let found := (found.mergeSort fun x y => Placement.steps x.1 x.2.1 ≤ Placement.steps y.1 y.2.1).take 12
  let ways := found.filterMap fun (s,e,h) => Placement.route? free s e h most
  let best ← ways.foldl (fun (m : Option (List (Placement.Cell × Nat))) x => if m.all (x.length < ·.length) then some x else m) none
  let first := w.things.size
  guard !best.isEmpty
  return {w with things := (w.things.modify i fun t => {t with ties := t.ties ++ [(first,"flow",1)]}) ++ beltOf first j best belt at_ cell}

/-! ## Seeds and progress -/

/-- All goods that a player can ever have: `first`, the goods of the materials in `stuffs` that the tools open, and what the recipes give from them. `tier` gives the best tier of the tools among some
goods, and `opens` tells whether a recipe has its station with some goods. Amounts and time do not count. So a good outside of this list is blocked by a tool, a station or an ingredient. -/
def getsOf (recipes : List Craft) (stuffs : List Stuff) (first : List String) (tier : List String → Float) (opens : Craft → List String → Bool := fun _ _ => true) : List String := Id.run do
  let mut have_ := first
  for _ in [0:recipes.length + stuffs.length + 1] do
    let now := have_
    let dug := stuffs.filterMap fun x => if x.good != "" && (0 < x.firm || x.phase != .solid) && x.hard ≤ tier now then some x.good else none
    let made := (recipes.filter fun r => opens r now && r.takes.all fun (g,_) => now.contains g).flatMap fun r => r.gives.map (·.1)
    have_ := (now ++ dug ++ made).eraseDups
    if have_.length = now.length then break
  return have_

/-- What a list of goods costs in raw goods, with whole runs of the first recipe for each good, and how often each recipe runs.
`once` lists for a recipe or a raw good what the player needs one time for
it, such as a tool or a station. Left units of a run serve the next need. -/
def costOf (recipes : List Craft) (goal : List (String × Nat)) (once : String → List String := fun _ => []) : List (String × Nat) × List (String × Nat) := Id.run do
  let count (l : List (String × Nat)) (g : String) : Nat := l.foldl (fun s (h,n) => if h == g then s+n else s) 0
  let mut need := goal
  let mut have_ : List (String × Nat) := []
  let mut raw : List (String × Nat) := []
  let mut ran : List (String × Nat) := []
  let mut tools : List String := []
  for _ in [0:40*(recipes.length+1)] do
    let some (g,_) := need.find? fun (g,_) => count have_ g < count need g | break
    let lack := count need g - count have_ g
    let name ← match recipes.find? fun r => 0 < count r.gives g with
      | some r =>
        let n := (lack + count r.gives g - 1)/count r.gives g
        have_ := have_ ++ r.gives.map fun (h,k) => (h,k*n)
        need := need ++ r.takes.map fun (h,k) => (h,k*n)
        ran := ran ++ [(r.name,n)]
        pure r.name
      | none =>
        have_ := have_ ++ [(g,lack)]
        raw := raw ++ [(g,lack)]
        pure g
    for t in once name do if !tools.contains t then
      tools := t :: tools
      need := need ++ [(t,1)]
  let sum (l : List (String × Nat)) : List (String × Nat) := ((l.map (·.1)).eraseDups).map fun g => (g,count l g)
  return (sum raw,sum ran)

/-- The raw goods of which a land holds less than `margin` times the need: the good, the amount in the cells and the need. Goods in `fed` come from somewhere else, such as plants and animals. This
counts cells only. A good can still lie in a bad place, so let `miners` play too. -/
def Ground.shorts (g : Ground) (need : List (String × Nat)) (margin : Nat := 1) (fed : List String := []) : List (String × Nat × Nat) := need.filterMap fun (good,n) =>
  let land := (g.law.stuffs.toList.map fun x => if x.good == good then g.count x.name else 0).sum
  if fed.contains good || margin*n ≤ land then none else some (good,land,n)

/-- The first seed from `seed` on whose land lacks nothing. Use it in the game, so that no player gets a land without a way to the goal. -/
def Terrain.fair? (t : Terrain) (l : Law) (need : List (String × Nat)) (seed : Nat) (margin : Nat := 1) (fed : List String := []) (tries : Nat := 20) : Option Nat :=
  (List.range tries).findSome? fun n => if ((t.make l (seed+n)).shorts need margin fed).isEmpty then some (seed+n) else none
theorem Terrain.fair?_sound {t : Terrain} {l : Law} {need : List (String × Nat)} {seed margin tries out : Nat} {fed : List String} (h : t.fair? l need seed margin fed tries = some out) :
    (t.make l out).shorts need margin fed = [] := by
  obtain ⟨n,_,h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · cases h; exact List.isEmpty_iff.mp ‹_›
  · cases h

/-- The number of uses after which a tool has paid for its work: it costs `price` seconds and turns `before` seconds for each use into `after`. `none` means never. -/
def payback? (price before after : Float) : Option Nat := if before ≤ after then none else some ((price/(before-after) - 1e-9).ceil.toUInt64.toNat)

end Gamelib.World.Matter
