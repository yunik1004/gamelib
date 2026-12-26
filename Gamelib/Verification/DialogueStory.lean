import Gamelib.Verification.Balance.Lab
import Gamelib.Verification.DialogueText
import Gamelib.Verification.Reachability.Explore

/-! Measure how much story a script has and what the choices mean: words and reading time for each way, the chance of random replies, choices that change
nothing later, the share of the text that one play shows and the new text of a second play.

A play is one way from the opening page to an ending. All results follow the visible replies. A reply whose key is not unique cannot be chosen, as in
`Script.step`. The functions read pages and states. They do not read the signals of an effect. -/

namespace Gamelib.Dialogue

/-- One way through a script. `keys` holds the text of each page in order, with all visible reply labels, because the player reads them all. -/
structure Play (A K R : Type) where
  inputs : List (Input A)
  keys : List K
  ending : R
  deriving Repr, DecidableEq

/-- Words between spaces. This count has no use for languages without spaces. -/
def wordCount (s : String) : Nat := ((s.splitOn " ").filter (· ≠ "")).length

/-- Seconds to read a text. The speed is an assumption: 180 words in a minute is slow and calm reading. Each page adds `page` seconds for the look and the input. -/
def readingTime (words pages : Nat) (perMinute : Nat := 180) (page : Rat := 1) : Rat := (60*words : Rat)/(max 1 perMinute : Nat) + page*pages

namespace Script
variable {N S A P K R E : Type} [DecidableEq A] (d : Script N S A P K R E)

/-- The visible inputs that work, with the next positions. -/
def moves (s : N × S) : List (Input A × (N × S)) :=
  match d.page s.1 with
  | .line .. => (d.step s .advance).toList.map fun c => (.advance,c.state)
  | .menu .. => (d.offers s).filterMap fun (a,_) => (d.step s (.choose a)).map fun c => (.choose a,c.state)
  | .ending .. => []

/-- The keys that the player reads at one position. -/
def shown (s : N × S) : List K := (d.visibleText s).map (·.key)

private def walk : Nat → Nat → N × S → Option (List (Play A K R) × Nat)
  | 0, _, _ => none
  | n+1, room, s =>
    let here := d.shown s
    match d.ending? s.1 with
    | some r => if room = 0 then none else some ([⟨[],here,r⟩],room-1)
    | none =>
      let next := d.moves s
      if next.isEmpty then none else
      next.foldlM (init := (([] : List (Play A K R)),room)) fun (out,room) (a,t) => do
        let (l,room) ← walk n room t
        return (out ++ l.map fun p => ⟨a :: p.inputs,here ++ p.keys,p.ending⟩,room)

/-- Every way through the script in the order of the replies. The answer is `none` if a way has more than `most` inputs, for example in a loop, if a menu has no open
reply, or if there are more than `cap` ways. So a list always holds all ways. -/
def plays? (most : Nat := 200) (cap : Nat := 5000) : Option (List (Play A K R)) := (d.walk (most+1) cap (d.start,d.initial)).map (·.1)

/-- One way for each seed. Each step takes a visible reply by chance. A way without an ending after `most` inputs is left out, so compare the length of the
result with the number of seeds. Use it if `plays?` finds too many ways. -/
def randomPlays (seeds : List Nat) (most : Nat := 1000) : List (Play A K R) :=
  seeds.filterMap fun seed => go (.ofSeed seed) most (d.start,d.initial)
where go (dice : Lab.Dice) : Nat → N × S → Option (Play A K R)
  | 0, s => (d.ending? s.1).map (⟨[],d.shown s,·⟩)
  | n+1, s => match d.ending? s.1 with
    | some r => some ⟨[],d.shown s,r⟩
    | none => do
      let next := d.moves s
      let (k,dice) := dice.roll next.length
      let (a,t) ← next[k]?
      let p ← go dice n t
      return ⟨a :: p.inputs,d.shown s ++ p.keys,p.ending⟩

/-- The totals over all ways: their number, the least and the greatest weight, and the chance of each ending for a player who takes a visible reply by chance at each menu. -/
structure Tally (R : Type) where
  ways : Nat
  least : Nat
  most : Nat
  chance : List (R × Rat)
  deriving Repr, DecidableEq

section Tally
variable [BEq N] [Hashable N] [BEq S] [Hashable S] [DecidableEq R]

private def add (l : List (R × Rat)) (r : R) (x : Rat) : List (R × Rat) :=
  if l.any (·.1 = r) then l.map fun p => if p.1 = r then (r,p.2+x) else p else l ++ [(r,x)]

private def count (weight : N × S → Nat) : Nat → N × S → StateT (Std.HashMap (N × S) (Tally R)) Option (Tally R)
  | 0, _ => failure
  | n+1, s => do
    if let some t := (← get)[s]? then return t
    let own := weight s
    let t ← match d.ending? s.1 with
      | some r => pure ⟨1,own,own,[(r,1)]⟩
      | none => do
        let all ← (d.moves s).mapM fun (_,t) => count weight n t
        let first :: rest := all | failure
        let share : Rat := 1/all.length
        pure ⟨(all.map (·.ways)).sum,own + rest.foldl (fun m t => min m t.least) first.least,own + rest.foldl (fun m t => max m t.most) first.most,
          all.foldl (fun l t => t.chance.foldl (fun l (r,x) => add l r (x*share)) l) []⟩
    modify (·.insert s t)
    return t

/-- Add up all ways without a list of them, so the number of ways can be huge. `weight` gives the words of one text. Each visit of a page counts. The answer is `none` if a way has more
than `most` inputs, for example in a loop, or if a menu has no open reply. -/
def tally? (weight : K → Nat) (most : Nat := 1000) : Option (Tally R) :=
  ((d.count (fun s => ((d.shown s).map weight).sum) (most+1) (d.start,d.initial)).run ∅).map (·.1)

/-- The chance that random replies reach one of the good endings. A high chance means that the player can guess. -/
def luck? (good : R → Bool) (most : Nat := 1000) : Option Rat :=
  (d.tally? (fun _ => 0) most).map fun t => ((t.chance.filter (good ·.1)).map (·.2)).sum

end Tally

section Same
variable [BEq N] [Hashable N] [BEq S] [Hashable S] [Hashable A] [BEq P] [Hashable P] [BEq K] [Hashable K] [BEq R] [Hashable R]

private def group {S T : Type} [BEq T] [Hashable T] (l : List S) (key : S → T) : List Nat × Nat := Id.run do
  let mut names : Std.HashMap T Nat := ∅
  let mut out := #[]
  for s in l do
    let k := key s
    let n := names.getD k names.size
    names := names.insert k n
    out := out.push n
  return (out.toList,names.size)

/-- Give each reachable position a number. Two positions have the same number exactly when each later sequence of inputs shows the same speakers, texts, replies and
endings. `none` means that more than `limit` inputs are needed to reach some position. -/
def futures? (limit : Nat := 1000) : Option (Std.HashMap (N × S) Nat) :=
  let r := d.system.exploreBy (fun s => (d.moves s).map (·.1)) limit
  if !r.complete then none else
  let all := r.paths.toList.map (·.1)
  let first := group all fun s => (d.line s.1,d.ending? s.1,d.choices s)
  let refine (now : List Nat × Nat) : List Nat × Nat :=
    let table : Std.HashMap (N × S) Nat := .ofList (all.zip now.1)
    group all fun s => (table.getD s 0,(d.moves s).map fun (a,t) => (a,table.getD t 0))
  -- Each round splits a group or changes nothing, so the number of positions limits the rounds.
  let last := Id.run do
    let mut now := first
    for _ in all do
      let next := refine now
      if next.2 = now.2 then break
      now := next
    return now
  some (.ofList (all.zip last.1))

/-- The position after up to `n` lines without a choice, with all positions on the way. -/
private def ahead : Nat → N × S → List (N × S)
  | 0, s => [s]
  | n+1, s => match d.page s.1 with
    | .line .. => s :: ((d.step s .advance).toList.flatMap fun c => ahead n c.state)
    | _ => [s]

/-- Pairs of replies in one menu that lead to the same story. `near` lines of answer may differ directly after the choice. With `near = 0` the two replies are the same
apart from their label. Such a choice is no fault by itself, but do not sell it as one that matters. The same menu can appear several times, once for each state.
`none` means that `limit` is too small. -/
def idleChoices? (near : Nat := 1) (limit : Nat := 1000) : Option (List ((N × S) × A × A)) := do
  let same ← d.futures? limit
  return same.toList.flatMap fun (s,_) =>
    let next := (d.moves s).filterMap fun (a,t) => match a with | .choose a => some (a,(d.ahead near t).filterMap (same[·]?)) | .advance => none
    next.zipIdx.flatMap fun ((a,x),i) => (next.drop (i+1)).filterMap fun (b,y) => if x.any y.contains then some (s,a,b) else none

end Same
end Script

/-! ## Several plays -/

namespace Play
variable {A K R : Type} [DecidableEq K]

/-- The words of all pages, with repeated pages. -/
def words (weight : K → Nat) (p : Play A K R) : Nat := (p.keys.map weight).sum

private def distinct (weight : K → Nat) (l : List K) : Nat := (l.eraseDups.map weight).sum

/-- The share of all different words in these plays that one play shows: the least and the greatest. `none` for an empty list or without words. -/
def shares? (weight : K → Nat) (plays : List (Play A K R)) : Option (Rat × Rat) :=
  let all := distinct weight (plays.flatMap (·.keys))
  if all = 0 then none else
  match plays.map fun p => (distinct weight p.keys : Rat)/all with
  | [] => none
  | x :: l => some (l.foldl min x,l.foldl max x)

/-- The words in `second` that `first` does not show. -/
def newWords (weight : K → Nat) (first second : Play A K R) : Nat := distinct weight (second.keys.filter (!first.keys.contains ·))

/-- The part of a second play that is new text, as a share of its different words. The player takes the second play with the most new words. The result is the least and the
greatest share over all first plays. -/
def secondPlay? (weight : K → Nat) (plays : List (Play A K R)) : Option (Rat × Rat) :=
  let best := plays.map fun p => (plays.foldl (init := ((0 : Nat),(0 : Rat))) fun b q =>
    let n := newWords weight p q
    if b.1 < n then (n,(n : Rat)/distinct weight q.keys) else b).2
  match best with
  | [] => none
  | x :: l => some (l.foldl min x,l.foldl max x)

/-- Texts of the first plays that none of the second plays shows. Give the plays after two different choices to see what a choice changes. -/
def only (first second : List (Play A K R)) : List K := (first.flatMap (·.keys)).eraseDups.filter fun k => !second.any (·.keys.contains k)

/-- Take each time the play with the most new words, until all text is known. The number of the plays is an upper bound for the plays that a player needs. -/
def cover (weight : K → Nat) (plays : List (Play A K R)) : List Nat := Id.run do
  let mut seen : List K := []
  let mut out := []
  for _ in plays do
    let mut best := (0,0)
    for (p,i) in plays.zipIdx do
      let n := distinct weight (p.keys.filter (!seen.contains ·))
      if best.1 < n then best := (n,i)
    if best.1 = 0 then return out.reverse
    out := best.2 :: out
    seen := seen ++ (plays[best.2]?.map (·.keys)).getD []
  return out.reverse

end Play
end Gamelib.Dialogue
