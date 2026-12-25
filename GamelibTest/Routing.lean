import Gamelib.Time.Routing.Search

open Gamelib
namespace RoutingTest

abbrev Cue := Booking Unit Nat

def long : Cue := ⟨(),0,⟨0,4,by decide⟩⟩
def early : Cue := ⟨(),1,⟨0,2,by decide⟩⟩
def late : Cue := ⟨(),2,⟨2,4,by decide⟩⟩
def extra : Cue := ⟨(),3,⟨4,5,by decide⟩⟩

def allowed (b : Cue) :=
  match b.task with
  | 1 => [false]
  | 2 => [true]
  | _ => [false,false,true]

def routes (xs : List Cue) :=
  (Booking.routeChannels allowed xs).map (·.map Prod.snd)

#guard routes [] == some []
#guard routes [long,early] == some [true,false]
#guard routes [early,late] == some [false,true]
#guard routes [long,long] == some [false,true]
#guard routes [long,long,long] == none
#guard routes [long,early,late] == none
#guard routes [long,late] == some [false,true]
#guard (Booking.channelConflict allowed [extra,long,early,late]).map (·.map Booking.task) ==
  some [0,1,2]
#guard (Booking.channelConflict allowed [long,early]).isNone
#guard (Booking.channelConflict (fun _ => ([] : List Bool)) [early,extra]).map
  (·.map Booking.task) == some [3]

#guard Booking.channelOptions allowed [long,early] 0 == some [true]
#guard Booking.channelOptions allowed [long,early,late] 0 == some []
#guard Booking.channelOptions allowed [long,long] 1 == some [false,true]
#guard Booking.channelOptions allowed [long] 1 == none
#guard (Booking.routeOn allowed [long,long] 0 true).map (·.map Prod.snd) == some [true,false]
#guard (Booking.routeOn allowed [long,early] 0 false).isNone
#guard (Booking.routeOn allowed [] 0 true).isNone

def unrestricted (_ : Cue) := [false,true]

#guard Booking.channelOptionsWith unrestricted [long,long] [(1,true)] 0 == some [false]
#guard Booking.channelOptionsWith unrestricted [long,long] [(1,true),(1,true)] 0 == some [false]
#guard Booking.channelOptionsWith unrestricted [long,long] [(0,false),(1,false)] 0 == some []
#guard Booking.channelOptionsWith unrestricted [long,long] [(2,false)] 0 == some []
#guard Booking.channelOptionsWith unrestricted [long,long] [(2,false)] 2 == none
#guard Booking.channelOptionsWith (fun _ => [true,true,false]) [early,late] [(1,true)] 0 ==
  some [true,false]

#guard match Booking.routePinned unrestricted [long,long,extra] [(2,true),(0,true),(1,true)] with
  | .conflict pins => pins == [(0,true),(1,true)]
  | _ => false
#guard match Booking.routePinned allowed [long,early,late] [(7,true)] with
  | .invalidRow p => p == (7,true)
  | _ => false
#guard match Booking.routePinned allowed [long,early,late] [(0,false)] with
  | .impossible => true
  | _ => false
#guard match Booking.routePinned allowed [long,early] [(0,true),(0,true)] with
  | .assigned ps => ps.map Prod.snd == [true,false]
  | _ => false
#guard match Booking.routePinned allowed [long] [(0,true),(0,false)] with
  | .conflict pins => pins == [(0,true),(0,false)]
  | _ => false

def weight (p : Nat × Bool) := if p.1 == 0 then 5 else 3

-- Keep the adjacent short clips on their preferred channel by moving the long one.
private def clips := [long,early,late,extra]
private def prefs := [(0,true),(1,true),(2,true)]
#guard match Booking.routePreferred unrestricted weight clips [(3,true)] prefs with
  | .assigned ps misses total =>
    ps.map Prod.snd == [false,true,true,true] && misses == [(0,true)] && total == 5
  | _ => false
#guard (Booking.routeWithin unrestricted weight clips [(3,true)] prefs 4).isNone
#guard (Booking.routeWithin unrestricted weight clips [(3,true)] prefs 5).map Prod.snd == some 5
#guard (Booking.routeWithin unrestricted weight clips [(0,true)] prefs 6).map Prod.snd == some 6
#guard (Booking.routeWithin unrestricted weight clips [(0,true)] prefs 5).isNone
#guard (Booking.routeWithin unrestricted weight clips [] [(4,false)] 100).isNone
#guard (Booking.routeWithin unrestricted weight [] [] [] 0).map Prod.snd == some 0
#guard match Booking.routePreferred allowed weight [long,long] [(0,true)] [(1,true),(1,true)] with
  | .assigned ps misses total =>
    ps.map Prod.snd == [true,false] && misses == [(1,true),(1,true)] && total == 6
  | _ => false
#guard match Booking.routePreferred allowed weight [early] [(0,true)] [] with
  | .impossible => true
  | _ => false
#guard match Booking.routePreferred allowed weight [early] [(0,true)] [(2,false)] with
  | .invalidRow p => p == (2,false)
  | _ => false

-- Each pair of requests is feasible, but together they leave three slots
-- competing for two distinct colors.
private def colors := List.replicate 3 [0,1,2]
private def restrictColor (i : Nat) : Assignment.Restriction Nat := ⟨i,(· < 2)⟩
#guard Assignment.diagnose (· != ·) restrictColor colors [0,1,2] == .conflict [0,1,2]
#guard Assignment.solveWith (· != ·) restrictColor colors [0,2] == some [0,2,1]
#guard Assignment.diagnose (· != ·) restrictColor colors [3,4] == .invalidRow 3
#guard Assignment.diagnose (· != ·) restrictColor [] [] == .assigned []
#guard Assignment.diagnose (· != ·) restrictColor [[]] [] == .impossible

-- A directed constraint applies from earlier rows to later rows.
#guard Assignment.solve (fun i j : Nat => i < j) [[2,0],[1,2],[2]] == some [0,1,2]
#guard Assignment.solve (fun i j : Nat => i < j) [[0],[],[2]] == none
#guard Assignment.solve (fun i j : Nat => i < j) [] == some []

#guard Assignment.classifyBy (fun i j : Nat => i < j) id [] == .unique []
#guard Assignment.classifyBy (fun i j : Nat => i < j) id [[2,1],[2,3]] ==
  .multiple [2,3] [1,2]
#guard Assignment.classifyBy (fun i j : Nat => i < j) id [[1,1],[2]] == .unique [1,2]
#guard Assignment.classifyBy (fun i j : Nat => i < j) id [[3],[2]] == .impossible
#guard Assignment.classifyBy (fun _ _ : Nat => true) (· % 2) [[1,3],[2,4]] == .unique [1,2]
#guard Assignment.support (fun i j : Nat => i < j) (· % 2) [[1,3],[2,4,5]] 1 == [0,1]

def eligible (mask : Nat) (b : Cue) :=
  [false,true].filter fun c => mask.testBit (2*b.task+c.toNat)

def assignments (mask : Nat) (xs : List Cue) :=
  (List.range 16).filter fun bits =>
    let channel := fun b : Cue => bits.testBit b.task
    xs.all (fun b => (eligible mask b).contains (channel b)) &&
    (List.range 5).all fun t =>
      [false,true].all fun c =>
        (xs.countP fun b => channel b == c && b.slot.start ≤ t && t < b.slot.stop) ≤ 1

private def brute (mask : Nat) (xs : List Cue) := !(assignments mask xs).isEmpty

-- The four task IDs index independent bits. Compare every projected choice
-- and the number of distinct routings with the complete truth table.
private def alternatives (xs : List Cue) (mask : Nat) : Bool :=
  let solutions := (assignments mask xs).map fun bits => xs.map fun b => bits.testBit b.task
  let legal := eligible mask
  let kind := match Booking.classifyChannels legal xs with
    | .impossible => solutions.isEmpty
    | .unique ps => solutions == [ps.map Prod.snd]
    | .multiple ps qs => ps.map Prod.snd != qs.map Prod.snd &&
        solutions.contains (ps.map Prod.snd) && solutions.contains (qs.map Prod.snd)
  kind && (List.range xs.length).all fun i =>
    let possible := [false,true].filter fun c => solutions.any fun sol => sol[i]? == some c
    Booking.channelOptions legal xs i == some possible &&
      [false,true].all fun c =>
        match Booking.routeOn legal xs i c with
        | none => !possible.contains c
        | some ps => solutions.contains (ps.map Prod.snd) && (ps.map Prod.snd)[i]? == some c

private def checkPins (xs : List Cue) (mask : Nat) : Bool :=
  let solutions := (assignments mask xs).map fun bits => xs.map fun b => bits.testBit b.task
  let works := fun (pins : List (Nat × Bool)) (cs : List Bool) =>
    pins.all fun p => cs[p.1]? == some p.2
  (List.range 16).all fun bits =>
    let pins := (List.range 4).map fun i => (i,bits.testBit i)
    match Booking.routePinned (eligible mask) xs pins with
    | .impossible => solutions.isEmpty
    | .invalidRow _ => false
    | .assigned ps => solutions.contains (ps.map Prod.snd) && works pins (ps.map Prod.snd)
    | .conflict core =>
      !core.isEmpty && core.all pins.contains && !(solutions.any (works core)) &&
      core.all fun p => solutions.any (works (core.erase p))

-- Pin the last occurrence and compare every preferred channel pattern on
-- the first three against every legal routing. Vary the inclusive budget too.
private def checkCosts (xs : List Cue) (mask : Nat) : Bool :=
  let solutions := (assignments mask xs).map fun bits => xs.map fun b => bits.testBit b.task
  (List.range 16).all fun bits =>
    let fixed := [(3,bits.testBit 3)]
    let wanted := (List.range 3).map fun i => (i,bits.testBit i)
    let valid := solutions.filter fun cs => cs[3]? == some (bits.testBit 3)
    let misses := fun (cs : List Bool) => wanted.filter fun p => cs[p.1]? != some p.2
    let price := fun cs => ((misses cs).map weight).sum
    let best := fun cs n => valid.contains cs && n == price cs && valid.all fun vs => n ≤ price vs
    let budget := bits % 12
    let bounded := match Booking.routeWithin (eligible mask) weight xs fixed wanted budget with
      | none => valid.all fun cs => price cs > budget
      | some (ps,n) => n ≤ budget && best (ps.map Prod.snd) n
    bounded && match Booking.routePreferred (eligible mask) weight xs fixed wanted with
      | .invalidRow _ => false
      | .impossible => valid.isEmpty
      | .assigned ps lost n => best (ps.map Prod.snd) n && lost == misses (ps.map Prod.snd)

def agrees (result : Except (List Cue) (List (Cue × Bool)))
    (answer : Option (List (Cue × Bool))) (conflict : Option (List Cue)) :=
  let key := fun b : Cue => (b.task,b.slot.start,b.slot.stop)
  let entry := fun e : Cue × Bool => (key e.1,e.2)
  match result with
  | .ok pairs => conflict.isNone && answer.map (List.map entry) == some (pairs.map entry)
  | .error core => answer.isNone && conflict.map (List.map key) == some (core.map key)

#guard Booking.routeChannelsOrConflict allowed [] matches .ok []
#guard Booking.routeChannelsOrConflict allowed [long,long,long] matches .error [_,_,_]
#guard Booking.routeStableOrConflict unrestricted Booking.task [long,long] matches .error [_,_]
#guard (Booking.channelChoices allowed long).map Prod.snd == [false,true]

private def check (xs : List Cue) (mask : Nat) : Bool :=
  let answer := Booking.routeChannels (eligible mask) xs
  agrees (Assignment.solveOrConflict Booking.coexist (Booking.channelChoices (eligible mask)) xs)
    answer (Booking.channelConflict (eligible mask) xs) &&
  agrees (Booking.routeChannelsOrConflict (eligible mask) xs) answer
    (Booking.channelConflict (eligible mask) xs) &&
  checkPins xs mask && checkCosts xs mask && alternatives xs mask && answer.isSome == brute mask xs &&
  match Booking.channelConflict (eligible mask) xs with
  | none => answer.isSome
  | some core =>
    answer.isNone && !brute mask core &&
    core.all fun x => brute mask (core.filter (·.task != x.task))

#guard (List.range 256).all (check [extra,long,early,late])
#guard (List.range 256).all (check [early,late,long,extra])
#guard (List.range 256).all (check [long,early,late,{extra with slot := ⟨1,3,by decide⟩}])
-- An impossible suffix should not branch on the 64 independent choices.
private def earlier : List Cue := (List.range 64).map fun i =>
  ⟨(),i+4,⟨5+i,6+i,by omega⟩⟩
#guard routes (earlier ++ [long,early,late]) == none

-- Chronological inputs can stop at touching endpoints. Unsorted inputs
-- must still inspect later occurrences with an earlier start.
private def sparse (n : Nat) :=
  let xs : List Cue := (List.range n).map fun i => ⟨(),i,⟨i,i+1,by omega⟩⟩
  let slots := List.replicate n false
  let legal := fun _ : Cue => [false,false,true]
  (Booking.auditRouting legal xs slots).ok &&
    (Booking.routeChannels legal xs).map (List.map Prod.snd) == some slots &&
    (Booking.routeChannelsOrConflict legal xs).toOption.map (List.map Prod.snd) == some slots &&
    (Booking.channelConflict legal xs).isNone

#guard sparse 50000
#guard (Booking.auditRouting unrestricted [early,extra,early] [false,false,false]).overlaps ==
  [(0,2)]
#guard (Booking.auditRouting unrestricted [early,early,late,late] [false,false,false,false]).overlaps ==
  [(0,1),(2,3)]
#guard (Booking.routeStable allowed (fun _ => ()) [early,late]).isNone
#guard routes [early,late] == some [false,true]

end RoutingTest

open Gamelib
namespace RoutingStableTest
open RoutingTest (Cue long early late extra allowed unrestricted weight eligible assignments agrees)

private def prompts : List Cue :=
  [⟨(),0,Window.mk 0 1⟩,⟨(),1,Window.mk 0 2⟩,⟨(),2,Window.mk 1 3⟩,⟨(),3,Window.mk 2 3⟩]

private def prompt (b : Cue) := b.task % 3
#guard (Booking.routeChannels unrestricted prompts).isSome
#guard (Booking.routeStable unrestricted prompt prompts).isNone
#guard (Booking.stableConflict unrestricted prompt (extra :: prompts)).map List.length == some 4

private def stableCheck (code mask : Nat) :=
  let key := fun b : Cue => code / (3^b.task) % 3
  let solutions := (assignments mask prompts).filter fun bits =>
    prompts.all fun a => prompts.all fun b =>
      key a != key b || bits.testBit a.task == bits.testBit b.task
  let answer := Booking.routeStable (eligible mask) key prompts
  agrees (Booking.routeStableOrConflict (eligible mask) key prompts) answer
    (Booking.stableConflict (eligible mask) key prompts) &&
  match answer with
  | none => solutions.isEmpty
  | some pairs => solutions.any fun bits =>
      pairs.map Prod.snd == prompts.map (fun b : Cue => bits.testBit b.task)

#guard (List.range 81).all fun code => (List.range 256).all (stableCheck code)

#guard (Booking.auditRouting unrestricted [] []).ok
#guard !(Booking.auditRouting unrestricted [] [false]).ok
#guard (Booking.auditRouting allowed [early,late] [false,true]).ok
#guard Booking.auditRouting allowed [long,early,late] [true,true] ==
  ⟨3,2,[1],[(0,1)],[]⟩
#guard Booking.auditRouting unrestricted [long,long,long] [false,false,false,true] ==
  ⟨3,4,[],[(0,1),(0,2),(1,2)],[]⟩
#guard Booking.auditStable unrestricted prompt prompts [false,true,false,true] ==
  ⟨4,4,[],[],[(0,3)]⟩
#guard (Booking.auditStable unrestricted (fun _ => ()) [early,late,extra]
  [false,true,false]).moved == [(0,1),(1,2)]
#guard (Booking.auditStable unrestricted (fun _ => ()) [early,late,extra]
  [false,false,false]).ok

-- The four task IDs coincide with their original indices. Check every
-- diagnostic against direct per-tick occupancy, including truncated input.
private def compareReport (mask bits n : Nat) :=
  let legal := eligible mask
  let slot := fun b : Cue => bits.testBit b.task
  let supplied := (List.range n).map bits.testBit
  let prefixRows := prompts.take n
  let invalid := (prefixRows.filter fun b => !(legal b).contains (slot b)).map Booking.task
  let pairs := prefixRows.flatMap fun a =>
    (prefixRows.filter fun b => a.task < b.task).map fun b => (a,b)
  let indices := fun p : Cue × Cue => (p.1.task,p.2.task)
  let overlap := (pairs.filter fun (a,b) => slot a == slot b &&
    (List.range 3).any fun t => a.slot.active t && b.slot.active t).map indices
  let moves := (pairs.filter fun (a,b) =>
    prompt a == prompt b && slot a != slot b).map indices
  let basic := Booking.auditRouting legal prompts supplied
  let stable := Booking.auditStable legal prompt prompts supplied
  Booking.checkRouting legal prompts supplied == basic.ok &&
    Booking.checkStable legal prompt prompts supplied == stable.ok &&
    basic == ⟨4,n,invalid,overlap,[]⟩ && stable == ⟨4,n,invalid,overlap,moves⟩ &&
    basic.ok == (n == 4 && invalid.isEmpty && overlap.isEmpty) &&
    stable.ok == (basic.ok && moves.isEmpty)

#guard (List.range 256).all fun mask => (List.range 16).all fun bits =>
  (List.range 6).all (compareReport mask bits)

private def draft := [false,true,true,true]
private def sequenceRows : List Cue :=
  [⟨(),0,Window.mk 0 1⟩,⟨(),1,Window.mk 0 2⟩,⟨(),2,Window.mk 2 3⟩,⟨(),3,Window.mk 3 4⟩]

-- The first and last rows share a key. Changing the last one is cheaper.
#guard match Booking.repairStable unrestricted prompt weight sequenceRows [] draft with
  | .assigned ps changes total =>
    ps.map Prod.snd == [false,true,true,false] && changes == [(3,true)] && total == 3
  | _ => false
#guard (Booking.repairStableWithin unrestricted prompt weight sequenceRows [] draft 2).isNone
#guard (Booking.repairStableWithin unrestricted prompt weight sequenceRows [] draft 3).map
  Prod.snd == some 3
#guard match Booking.repairStable unrestricted prompt weight sequenceRows [(3,true)] draft with
  | .assigned ps changes total =>
    ps.map Prod.snd == [true,false,true,true] && changes == [(0,false),(1,true)] && total == 8
  | _ => false
#guard match Booking.repairStable unrestricted prompt weight sequenceRows [(3,true),(0,false)] [] with
  | .impossible => true
  | _ => false
#guard match Booking.repairStable unrestricted prompt weight sequenceRows [] (draft ++ [true]) with
  | .invalidRow p => p == (4,true)
  | _ => false
#guard (Booking.repairStableWithin unrestricted prompt weight sequenceRows [(4,true)] [] 99).isNone
#guard (Booking.repairStableWithin unrestricted prompt weight sequenceRows [] [false] 0).isSome
#guard (Booking.repairStableWithin unrestricted prompt weight [] [] [] 0).isSome

private def checkRepair (mask : Nat) :=
  let legal := eligible mask
  let stable := (assignments mask sequenceRows).filter fun b => b.testBit 0 == b.testBit 3
  (List.range 32).all fun bits =>
    let fixed := [(2,bits.testBit 4)]
    let slots := (List.range 4).map bits.testBit
    let valid := (stable.filter fun b => b.testBit 2 == bits.testBit 4).map fun b =>
      (List.range 4).map b.testBit
    let changed := fun cs : List Bool => (List.range 4).filterMap fun i =>
      if cs[i]? != slots[i]? then some (i,bits.testBit i) else none
    let price := fun cs => ((changed cs).map weight).sum
    let best := fun cs n => valid.contains cs && price cs == n && valid.all fun v => n ≤ price v
    let budget := bits % 15
    let bounded := match Booking.repairStableWithin legal prompt weight sequenceRows fixed slots budget with
      | none => valid.all fun cs => budget < price cs
      | some (ps,n) => n ≤ budget && best (ps.map Prod.snd) n
    bounded && match Booking.repairStable legal prompt weight sequenceRows fixed slots with
      | .invalidRow _ => false
      | .impossible => valid.isEmpty
      | .assigned ps edits n =>
        let cs := ps.map Prod.snd
        best cs n && edits == changed cs && (Booking.auditStable legal prompt sequenceRows cs).ok

#guard (List.range 256).all checkRepair

private def locks := [(0,false),(2,true),(3,true)]

#guard match Booking.routeStablePinned unrestricted prompt sequenceRows locks with
  | .conflict core => core == [(0,false),(3,true)]
  | _ => false
#guard match Booking.routeStablePinned unrestricted prompt prompts [] with
  | .impossible => true
  | _ => false
#guard match Booking.routeStablePinned unrestricted prompt sequenceRows [(4,true)] with
  | .invalidRow p => p == (4,true)
  | _ => false
#guard match Booking.routeStablePinned unrestricted prompt sequenceRows [(3,true),(3,true)] with
  | .assigned ps => (ps.map Prod.snd)[0]? == some true
  | _ => false

#guard Booking.stableOptions unrestricted prompt sequenceRows locks 3 == some []
#guard Booking.stableOptions unrestricted prompt sequenceRows (locks.eraseIdx 2) 3 == some [false]
#guard Booking.stableOptions unrestricted prompt sequenceRows (locks.eraseIdx 0) 1 == some [false]
#guard Booking.stableOptions unrestricted prompt sequenceRows [(4,true)] 0 == some []
#guard Booking.stableOptions unrestricted prompt sequenceRows [] 4 == none
#guard Booking.stableOptions (fun _ => [true,true,false]) prompt sequenceRows [] 0 ==
  some [true,false]

-- Compare every row's choices with all ordinary and stable assignments satisfying the pins.
private def checkStablePins (mask : Nat) :=
  let legal := eligible mask
  let all := assignments mask sequenceRows
  let stable := all.filter fun b => b.testBit 0 == b.testBit 3
  let works := fun (pins : List (Nat × Bool)) (b : Nat) =>
    pins.all fun p => b.testBit p.1 == p.2
  (List.range 16).all fun bits =>
    let fixed := [(0,bits.testBit 0),(3,bits.testBit 1)] ++
      (if bits.testBit 2 then [(2,bits.testBit 3)] else [(1,bits.testBit 3)])
    let ordinary := all.filter (works fixed)
    let feasible := stable.filter (works fixed)
    let options := (List.range 4).all fun i =>
      Booking.channelOptionsWith legal sequenceRows fixed i ==
        some ([false,true].filter fun c => ordinary.any fun b => b.testBit i == c) &&
      Booking.stableOptions legal prompt sequenceRows fixed i ==
        some ([false,true].filter fun c => feasible.any fun b => b.testBit i == c)
    options && match Booking.routeStablePinned legal prompt sequenceRows fixed with
      | .invalidRow _ => false
      | .impossible => stable.isEmpty
      | .assigned ps => feasible.any fun b =>
        ps.map Prod.snd == (List.range 4).map b.testBit
      | .conflict core =>
        !core.isEmpty && core.all fixed.contains && !(stable.any (works core)) &&
          core.all fun p => stable.any (works (core.erase p))

#guard (List.range 256).all checkStablePins

end RoutingStableTest
