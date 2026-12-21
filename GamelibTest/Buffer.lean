import Gamelib.Interaction.BufferTuning.Indexed
import Gamelib.Time.Schedule.Window

namespace BufferTest
open Gamelib Gamelib.InputBuffer

private def landing : Window := ⟨3,5,by decide⟩
private def extended (extra : Nat) := Window.mk 4 (7 + extra)
#guard (extended 0).active 6 && !(extended 0).active 7
#guard (extended 1).active 7 && !(extended 1).active 8
private def assisted (enabled : Bool) := Window.mk 3 (if enabled then 9 else 7)
#guard !(assisted false).active 7 && (assisted true).active 7 && !(assisted true).active 9
example (start : Nat) (enabled : Bool) :
    (Window.mk start (if enabled then start + 2 else start + 1)).active (start + 1) = enabled := by
  cases enabled <;> simp [Window.active]
example (start extra : Nat) : (Window.mk start (start + extra + 1)).active (start + extra) := by
  simp [Window.active]

#guard Window.ofBounds? 3 5 == some landing
#guard (Window.ofBounds? 3 3).isNone
#guard (Window.ofBounds? 4 3).isNone
#guard (Window.ofBounds? 0 1).map (·.active 1) == some false
#guard (List.range 12).all fun start => (List.range 12).all fun stop =>
  (List.range 13).all fun t =>
    (Window.ofBounds? start stop).any (·.active t) == (start ≤ t && t < stop)
private def beat : Interval Nat := ⟨3,4,by decide⟩
#guard beat.toWindow == landing
#guard beat.toWindow.active 4 && !beat.toWindow.active 5
#guard firstEligible? beat.toWindow 4 0 0 == some 4
#guard firstEligible? beat.toWindow 5 0 0 == none
#guard (Interval.toWindow ⟨0,0,by decide⟩).stop == 1
#guard (Window.toInterval ⟨0,1,by decide⟩).last == 0
#guard firstEligible? landing 1 2 0 == some 3
#guard firstEligible? landing 0 2 0 == none
#guard firstEligible? landing 1 2 0 (some 3) == none
#guard firstEligible? landing 1 2 0 (some 4) == some 3
#guard firstEligible? landing 5 0 0 == none
#guard firstEligible? landing 5 0 1 == some 5
#guard firstEligible? landing 6 0 1 == none
#guard firstEligible? ⟨0,1,by decide⟩ 0 0 0 == some 0

-- Scan each tick independently, including releases before the press.
private def agreesWithScan : Bool := Id.run do
  for w in ([⟨0,1,by decide⟩,landing,⟨5,9,by decide⟩] : List Window) do
    for press in [:11] do
      for life in [:5] do
        for grace in [:4] do
          for release in none :: (List.range 13).map some do
            let expected := (List.range (w.stop + grace)).find? fun t =>
              (w.active t || w.stop ≤ t) && press ≤ t && t - press ≤ life &&
                release.all (fun r => t < r)
            if firstEligible? w press life grace release != expected then return false
  return true

#guard agreesWithScan

-- Each action becomes available at its own tick. It then takes one tick.
private def game : System Nat (Timed Nat Nat) Nat where
  initial := 0
  step ready input :=
    if ready ≤ input.atTime && input.event ≤ input.atTime then
      some ⟨input.atTime+1,[input.event,input.atTime]⟩
    else none

private def play (cap : Nat) (xs : Timeline Nat (InputBuffer.Input Nat)) :=
  ((system game (fun _ => 3) cap).replay xs).map fun out =>
    (out.state.game,out.state.pending.map (·.event),
      out.signals.map fun r => (r.request.event,r.request.atTime,r.atTime,r.outcome))

#guard play 1 [⟨0,.submit 3⟩,⟨3,.tick⟩,⟨4,.tick⟩] ==
  some (4,[],[(3,0,3,.executed [3,3])])
#guard play 1 [⟨0,.submit 3⟩,⟨4,.tick⟩] == some (0,[],[(3,0,4,.expired)])
#guard play 1 [⟨0,.submit 3⟩,⟨1,.submit 1⟩,⟨3,.tick⟩] ==
  some (4,[],[(1,1,1,.executed [1,1]),(3,0,3,.executed [3,3])])
#guard play 1 [⟨0,.submit 3⟩,⟨1,.submit 2⟩] == some (0,[3],[(2,1,1,.overflow)])
#guard play 1 [⟨0,.submit 2⟩,⟨2,.submit 1⟩] == some (3,[1],[(2,0,2,.executed [2,2])])
#guard play 0 [⟨0,.submit 0⟩,⟨0,.submit 0⟩] ==
  some (1,[],[(0,0,0,.executed [0,0]),(0,0,0,.overflow)])
#guard play 2 [⟨0,.submit 3⟩,⟨0,.submit 3⟩,⟨3,.tick⟩,⟨4,.tick⟩] ==
  some (4,[],[(3,0,3,.executed [3,3]),(3,0,4,.expired)])
#guard play 2 [⟨0,.submit 3⟩,⟨0,.submit 2⟩,⟨5,.cancel⟩,⟨6,.tick⟩] ==
  some (0,[],[(3,0,5,.cancelled),(2,0,5,.cancelled)])
#guard play 1 [⟨3,.tick⟩,⟨2,.cancel⟩] == none
#guard play 1 [⟨3,.tick⟩,⟨2,.submit 2⟩] == none

private def compare (cap a b c t : Nat) :=
  let requests := [(0,a),(1,b),(2,c)]
  let xs := requests.map fun (time,x) => (⟨time,InputBuffer.Input.submit x⟩ : Timed Nat _)
  let sys := system game (fun x => x % 4) cap
  -- Nothing can execute before tick 3. Expirations can free space at ticks 1 and 2.
  let queue := requests.foldl (fun (state : List (Nat × Nat) × List ((Nat × Nat) × Outcome Nat)) item =>
    let (kept,gone) := state.1.partition fun (time,x) => item.1 ≤ time + x % 4
    let history := state.2 ++ gone.map (fun x => (x,.expired))
    if kept.length < cap then (kept ++ [item],history)
    else (kept,history ++ [(item,.overflow)])) ([],[])
  let pending := queue.1
  let alive := pending.filter fun (time,x) => t ≤ time + x % 4
  let first := alive.find? fun (_,x) => x ≤ t
  let remaining := alive.eraseP fun (_,x) => x ≤ t
  let expired := pending.filter fun (time,x) => time + x % 4 < t
  let reports := queue.2 ++
    (expired.map fun x => (x,.expired)) ++
    first.toList.map fun x => (x,.executed [x.2,t])
  (sys.replay (xs ++ [⟨t,.tick⟩])).any fun out =>
    (out.state.pending.map fun p => (p.atTime,p.event)) == remaining &&
    (out.signals.map fun r => ((r.request.atTime,r.request.event),r.outcome)) == reports

example : ((List.range 5).all fun cap => (List.range 5).all fun a =>
    (List.range 5).all fun b => (List.range 5).all fun c =>
      (List.range 6).all fun t => compare cap (a+3) (b+3) (c+3) (t+3)) = true := by native_decide

private def sample : Timeline Nat (InputBuffer.Input Nat) :=
  [⟨0,.submit 4⟩,⟨1,.submit 5⟩,⟨2,.tick⟩,⟨4,.tick⟩]

#guard (profile game (fun _ => 2) 1 sample).any fun b =>
  b.capacity.first == 1 && b.capacity.stop == some 2 &&
  (b.forAction 4).first == 2 && (b.forAction 4).stop == some 4 &&
  (b.forAction 5).first == 0 && (b.forAction 5).stop.isNone &&
  b.accepts (fun x => if x == 4 then 3 else 0) 1
#guard (profile game (fun _ => 2) 3 sample).any fun b =>
  b.capacity.first == 2 && b.capacity.stop.isNone &&
  (b.forAction 5).first == 1 && (b.forAction 5).stop == some 3
#guard (profile game (fun _ => 2) 1 [⟨1,.tick⟩,⟨0,.cancel⟩]).isNone
#guard (profile game (fun _ => 0) 0 []).any fun b => b.accepts (fun _ => 100) 4
#guard (profile game (fun _ => 4) 1 [⟨0,.submit 4⟩,⟨10,.cancel⟩]).any fun b =>
  b.accepts (fun _ => 0) 1 && b.accepts (fun _ => 100) 1
#guard (profile game (fun _ => 2) 1 sample).any fun b =>
  (profile game (fun _ => 2) 3 sample).any fun c => (b.combine c).capacity.closest? 3 == none

private def snapshot (life : Nat → Nat) (cap : Nat) (xs : Timeline Nat (InputBuffer.Input Nat)) :=
  (recordFrom game life cap {game := game.initial} xs).map fun trace =>
    trace.map fun out =>
      (out.state.game,out.state.now,out.state.pending.map (fun x => (x.atTime,x.event)),
        out.signals.map (fun r => (r.request.atTime,r.request.event,r.atTime,r.outcome)))

private def exactProfile (n c x y : Nat) :=
  let life := fun a => if a == 4 then x else y
  let inputs := sample ++ [⟨5,.submit 5⟩,⟨6,.submit 4⟩,⟨7,.cancel⟩]
  let reference := snapshot life c inputs
  (profile game life c inputs).any fun b =>
    (List.range 4).all fun cap =>
      (List.range n).all fun i => (List.range n).all fun j =>
        let other := fun a => if a == 4 then i else j
        let same := reference == snapshot other cap inputs
        b.accepts other cap == same &&
          (b.capacity.accepts cap && (b.forAction 4).accepts i && (b.forAction 5).accepts j) == same

example : ((List.range 4).all fun cap =>
    (List.range 6).all fun x => (List.range 6).all (exactProfile 6 cap x)) = true := by native_decide

#guard (profile game (fun _ => 2) 1 sample).any fun a =>
  (profile game (fun _ => 2) 3 sample).any fun b =>
    match Bounds.tune [("overflow",a),("queued",b)] (fun _ => 2) 2 with
    | .error (.capacity,r,s) => r.output == "queued" && s.output == "overflow"
    | _ => false

#guard (profile game (fun _ => 2) 1 sample).any fun a =>
  (profile game (fun _ => 4) 1 sample).any fun b =>
    match Bounds.tune [("expired",a),("ran",b)] (fun _ => 2) 1 with
    | .error (.lifetime key,r,s) =>
      key == 4 && r.output == "ran" && s.output == "expired" && r.first == 4 && s.stop == some 4
    | _ => false

#guard (profile game (fun _ => 3) 1 sample).any fun a =>
  (profile game (fun _ => 2) 1 [⟨0,.submit 5⟩,⟨2,.tick⟩]).any fun b =>
    match Bounds.tune [(0,a),(1,b)] (fun x => if x == 5 then 0 else 10) 4 with
    | .ok (times,size) => size == 1 && times 4 == 3 && times 5 == 2 && times 99 == 10
    | _ => false

#guard match Bounds.tune ([] : List (Unit × Bounds Nat)) id 100 with
  | .ok (times,size) => size == 100 && times 73 == 73
  | _ => false

example {A L : Type} [DecidableEq A] [Hashable A] (profiles : List (L × Bounds A))
    (times : A → Nat) (size : Nat) :
    Bounds.tuneIndexed profiles times size = Bounds.tune profiles times size :=
  Bounds.tuneIndexed_eq profiles times size

#guard match Bounds.tuneIndexed ([] : List (Unit × Bounds Nat)) id 100 with
  | .ok (times,size) => size == 100 && times 73 == 73
  | _ => false

-- Repeated recording labels and hash collisions must preserve the first conflicting
-- action and the first rows tied for each bound.
private def early : Bounds Nat :=
  { capacity := ⟨"queued",1,some 3,()⟩
    limits := [⟨"first",0,some 4,9⟩,⟨"other",0,some 2,3⟩,⟨"also",0,some 4,9⟩] }
private def late : Bounds Nat :=
  { limits := [⟨"other",2,none,3⟩,⟨"last",4,none,9⟩,⟨"tie",4,none,9⟩] }

#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  match Bounds.tuneIndexed [("run",early),("run",late)] id 0 with
  | .error (.lifetime 9,r,s) =>
    (r.label,r.first,r.stop,r.output) == ("last",4,none,"run") &&
    (s.label,s.first,s.stop,s.output) == ("first",0,some 4,"run")
  | _ => false

#guard match Bounds.tuneIndexed [(0,early),(1,{late with capacity := ⟨"full",3,none,()⟩})] id 0 with
  | .error (.capacity,r,s) => (r.output,s.output) == (1,0)
  | _ => false

#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  match Bounds.tuneIndexed [(0,early),(0,{limits := [⟨"floor",2,none,9⟩]})] id 0 with
  | .ok (times,size) => size == 1 && [9,3,8].map times == [3,1,8]
  | _ => false

#guard
  let actions := List.range 100000
  let profile : Bounds Nat := { limits := actions.map fun a => ⟨"ready",a+1,none,a⟩ }
  match Bounds.tuneIndexed [((),profile)] id 17 with
  | .ok (times,size) => size == 17 && times 100000 == 100000 && actions.all (fun a => times a == a+1)
  | _ => false

private def checkTune (x y c d : Nat) :=
  let inputs := [⟨0,.submit 4⟩,⟨1,.submit 4⟩,⟨3,.tick⟩,⟨4,.tick⟩]
  let run := fun n cap => snapshot (fun _ => n) cap inputs
  let left := run x c
  let right := run y d
  let fits := fun n cap => left == run n cap && right == run n cap
  let distance := fun n cap => (n-2)+(2-n)+(cap-1)+(1-cap)
  (profile game (fun _ => x) c inputs).any fun a =>
    (profile game (fun _ => y) d inputs).any fun b =>
      match Bounds.tune [(0,a),(1,b)] (fun _ => 2) 1 with
      | .error (_,r,s) => r.output != s.output &&
        (List.range 6).all fun t => (List.range 4).all fun k => !fits t k
      | .ok (f,n) => fits (f 4) n &&
        (List.range 6).all fun t => (List.range 4).all fun k =>
          !fits t k || distance (f 4) n ≤ distance t k

example : ((List.range 6).all fun x => (List.range 6).all fun y =>
    (List.range 4).all fun c => (List.range 4).all (checkTune x y c)) = true := by native_decide

-- A late match leaves blocked requests in arrival order before the untouched tail.
private def blocked : Timeline Nat Nat := (List.range 300000).map fun i => ⟨0,i+3⟩
#guard let (hit,rest) := select game 0 2 blocked
  hit.isNone && rest == blocked
#guard
  let (hit,rest) := select game 0 2 (blocked ++ [⟨1,2⟩,⟨2,1⟩])
  (hit.any fun (req,out) => req.atTime == 1 && out.signals == [2,2]) &&
    rest == (blocked ++ [⟨2,1⟩])

private def ticks : Timeline Nat (InputBuffer.Input Nat) :=
  (List.range 300000).map fun i => ⟨i,.tick⟩
#guard (recordFrom game (fun _ => 1) 1 {game := 0} ticks).any fun frames =>
  frames.map (·.state.now) == List.range 300000
#guard (recordFrom game (fun _ => 1) 1 {game := 0} (ticks ++ [⟨0,.cancel⟩])).isNone

end BufferTest
