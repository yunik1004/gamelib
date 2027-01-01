import Gamelib.Interaction.BodyPlay

open Gamelib Gamelib.BodyPlay

namespace BodyPlayTest

/-! ## Body and reach -/
def body : Body := {name := "standing"}
def chair : Body := {body with seat := some 450}
#guard (body.eye,body.shoulder,body.arm) == (1591,1390,656)
#guard (chair.eye,chair.shoulder,chair.arm) == (1225,1024,656)
#guard body.spot {side := 500,up := 500,ahead := 700} == ⟨328,1718,459⟩
-- A player who cannot lift the arms gets the place at the shoulder.
#guard ({body with raise := 0} : Body).spot {side := 500,up := 500,ahead := 700} == ⟨328,1390,459⟩
#guard body.zone .right ⟨219,1390,492⟩ == .easy
#guard body.zone .right ⟨219,1390,493⟩ == .stretched
#guard body.zone .right ⟨219,1390,657⟩ == .out
#guard body.zone .right ⟨-300,1390,100⟩ == .out
#guard body.zone .left ⟨-300,1390,100⟩ == .easy
#guard ({body with hands := [.right]} : Body).zone .left ⟨-300,1390,100⟩ == .out
#guard body.hold .right ⟨219,1390,2000⟩ ⟨0,0,0⟩ == ⟨219,1390,656⟩

/-! ## Motion -/
#guard needs 4000 40000 400 == 200
#guard needs 1000 10000 1000 == 1100
#guard needs 0 10 10 == 1000000
#guard glide 1000 10000 20 ⟨0,0,0⟩ ⟨0,0,0⟩ ⟨500,0,0⟩ == (⟨4,0,0⟩,⟨200,0,0⟩)
#guard (Nat.fold 200 (fun _ _ (p,v) => glide 1000 10000 20 p v ⟨500,0,0⟩) ((⟨0,0,0⟩,⟨0,0,0⟩) : Vec3 × Vec3)).1 == ⟨500,0,0⟩
def skill : Skill := .exact
-- Less time gives a larger error.
def person : Skill := {name := "person",beat := 40}
#guard person.spread 500 200 > person.spread 500 400
#guard person.spread 500 5000 == person.steady
#guard near ⟨0,3,5⟩ ⟨0,0,0⟩ ⟨0,0,10⟩ 3 && !near ⟨0,3,5⟩ ⟨0,0,0⟩ ⟨0,0,10⟩ 2 && !near ⟨0,0,14⟩ ⟨0,0,0⟩ ⟨0,0,10⟩ 3
#guard along ⟨10,0,0⟩ ⟨5,0,0⟩ 1000 && !along ⟨10,0,0⟩ ⟨0,5,0⟩ 1 && !along ⟨0,0,0⟩ ⟨0,5,0⟩ (-1000)

/-! ## Throws -/
#guard (lands ⟨0,1000,400⟩ (launch ⟨0,1000,400⟩ ⟨300,800,2000⟩) ⟨300,800,2000⟩).any (· ≤ 30)
#guard lands ⟨0,0,0⟩ ⟨0,100,1000⟩ ⟨0,2000,2000⟩ == none

/-! ## Play -/
def stick : Tool := {name := "stick",long := 500}
def rules : Rules := {travel := 200}
def hit (t : Nat) (h : Which) (x y : Int) (way : Int × Int) : Call := ⟨t,h,{side := x,up := y,ahead := 1150},.strike way⟩
def chart : Chart := {name := "test",long := 9000,calls := #[hit 2000 .right 300 (-300) (0,-1),hit 2500 .left (-300) (-300) (1,0),⟨3500,.both,{},.under 500 300⟩,
  ⟨4500,.right,{side := 350,up := -300,ahead := 650},.toss {side := 400,up := -700,ahead := 2500} 1000⟩,⟨7000,.both,{up := -100,ahead := 600},.hold {up := -400,ahead := 0} 1000⟩]}
def setup : Setup := {body,skill,tool := stick,rules}
def marks (s : Setup) (c : Chart := chart) : List Mark := (play s c (.ofSeed 1)).marks.toList
#guard marks setup == [.good,.good,.good,.good,.good]
#guard issues setup chart == []
#guard marks setup == marks setup
-- A turn of the wrist counts only if the rules ask for no way of the hand.
def lazy : Skill := {skill with stroke := 90,wrist := 600}
#guard (marks {setup with skill := lazy}).take 2 == [.tiny,.tiny]
#guard (marks {setup with skill := lazy,rules := {}}).take 2 == [.good,.good]
#guard (marks {setup with skill := {skill with style := .still}}).drop 2 == [.missed,.missed,.missed]
#guard (marks {setup with body := {body with duck := 0},fit := body})[2]? == some .missed
-- The light goes out after two misses.
#guard (play {setup with skill := {skill with style := .still},rules := {rules with life := 100,loss := 60}} chart (.ofSeed 1)).out.any (· < 3000)
-- A miss while the headset does not see the hand costs no light.
def blind : Setup := {setup with rig := {drops := 1000,gone := 2000}}
#guard (marks blind).take 2 == [.lost,.lost]
#guard (play blind {chart with calls := chart.calls.take 2} (.ofSeed 1)).light == 1000
#guard (play {blind with rules := {rules with mercy := false}} {chart with calls := chart.calls.take 2} (.ofSeed 1)).light == 880

-- A thing that is never thrown falls down and costs its own share.
def holder : Setup := {setup with skill := {skill with style := .keeps},rules := {rules with spill := 5000}}
#guard marks holder == [.good,.good,.good,.missed,.good]
#guard (play holder chart (.ofSeed 1)).light == 1000-5*60+12
-- The strike of the other hand waits behind the spark. It cannot bring the light back after the spark took all of it.
def doused : Chart := {name := "doused",long := 6000,calls := #[⟨2000,.right,{side := 350,up := -300,ahead := 650},.toss {side := 400,up := -700,ahead := 2500} 1000⟩,
  hit 2500 .left (-300) (-300) (1,0)]}
#guard let r := play {holder with rules := {rules with life := 100,spill := 5000}} doused (.ofSeed 1); r.marks == #[.missed,.good] && r.light == 0 && r.out.isSome
-- One play without a loss of light tells the result for each loss and gain.
def shaky : Setup := {setup with skill := {skill with beat := 90}}
def lasting (loss gain : Nat) : List (Bool × Bool) := (List.range 40).map fun n =>
  let r := {rules with life := 300,loss,gain}
  ((play {shaky with rules := r} chart (.ofSeed n)).won,r.lasts chart (play {shaky with rules := {r with loss := 0}} chart (.ofSeed n)).marks)
#guard [(150,10),(299,0),(300,0),(100,40)].all fun (l,g) => (lasting l g).all fun (a,b) => a == b
#guard (lasting 300 0).any (·.1) && (lasting 300 0).any (!·.1)
/-! ## Time and delay -/
/-- Good calls and the mean time from the call to the touch, in many plays. -/
def beats (k : Skill) (rig : Rig) : Nat × Int :=
  let l := (List.range 60).map fun n => play {setup with skill := k,rig} {chart with calls := chart.calls.take 2} (.ofSeed n)
  let e := l.flatMap (·.errors.toList)
  ((l.map (·.good)).sum,e.sum/max 1 e.length)
def timed : Skill := {skill with beat := 40}
-- Without a delay, the touch comes on the beat, for the exact player and for a person.
#guard (beats skill {lag := 0,jitter := 0}).2.natAbs ≤ 10 && (beats timed {lag := 0,jitter := 0}).2.natAbs ≤ 10
-- A habit moves the touch by its own size.
#guard ((beats {skill with offset := 40} {lag := 0,jitter := 0}).2-(beats skill {lag := 0,jitter := 0}).2-40).natAbs ≤ 5
-- A hidden delay never helps, a visible one costs less, and a changing one hurts also a player who sees it.
def hidden (n : Nat) : Nat := (beats {timed with adapts := 0} {lag := n,jitter := 0}).1
#guard hidden 120 < hidden 60 && hidden 60 < hidden 0
#guard hidden 100 < (beats timed {lag := 100,jitter := 0}).1
#guard (beats timed {lag := 0,jitter := 100}).1 < hidden 0
-- No call stays open in a finished play, also if the delay changes.
#guard (List.range 60).all fun n => let r := play {setup with rig := {jitter := 120}} chart (.ofSeed n); !r.won || !r.marks.contains .open_

/-! ## Room -/
def small : Room := {ground := {arena := some ⟨(-2000,-500),(2000,700)⟩}}
#guard 0 < (play {setup with room := small} chart (.ofSeed 1)).bumps
#guard (play setup chart (.ofSeed 1)).bumps == 0
#guard small.clear ⟨0,0,700⟩ 0 && !small.clear ⟨0,0,701⟩ 0
def visit : Room := {ground := {},guests := #[{at_ := (0,900),from_ := 1000,to := 3000}],watch := 1000}
-- The game waits for the guest and nobody is hurt.
#guard let r := play {setup with room := visit} chart (.ofSeed 1); r.time == 11020 && r.bumps == 0
#guard 0 < (play {setup with room := {visit with watch := 0}} chart (.ofSeed 1)).bumps

/-! ## Audit -/
def one (c : Call) (s : Setup := setup) : List Issue := issues s {name := "one",long := 9000,calls := #[c]}
#guard one (hit 2000 .right 300 1500 (0,1)) == [.reach 0 .right]
#guard one ⟨2000,.both,{},.under 1100 300⟩ == [.deep 0]
#guard one (hit 9500 .right 300 0 (0,1)) == [.order 0]
#guard one ⟨2000,.right,{side := 350,up := -300,ahead := 650},.toss {ahead := 9000} 1000⟩ == [.throw_ 0]
#guard one (hit 2000 .right 300 0 (0,1)) {setup with room := small} == [.wall 0]
#guard one (hit 2000 .right 300 (-300) (0,1)) {setup with body := chair,fit := body} == []
#guard one (hit 2000 .right 300 300 (0,1)) {setup with body := chair,fit := body} == [.reach 0 .right]
def two (a b : Call) : List String := (issues setup {name := "two",long := 9000,calls := #[a,b]}).map (·.kind)
#guard two (hit 2000 .right 300 0 (0,1)) (hit 2200 .right 300 0 (0,1)) == ["rushed"]
#guard two (hit 2000 .right 300 0 (0,1)) (hit 2800 .right 300 0 (0,1)) == []
#guard two (hit 2000 .right (-150) 0 (0,1)) (hit 2000 .left 150 0 (0,1)) == ["crossed"]

/-! ## Charts for other bodies -/
#guard chart.suited body == chart
#guard (chart.suited {body with hands := [.right],duck := 100}).calls.toList.map (fun c => (c.at_,c.hand)) == [(2000,.right),(4500,.right),(7000,.right)]

/-! ## Ways and eyes -/
def u : Unease := {}
#guard u.points 90 {ms := 1000,seen := 1000,felt := 1000} == 0
#guard u.points 90 {ms := 1000,seen := 1000} == 5000
#guard u.points 90 {ms := 1000,seen := 1000,hidden := 1000} == 2000
#guard u.points 60 {ms := 1000,seen := 1000} > u.points 90 {ms := 1000,seen := 1000}
#guard (journey u 90 1000 (Leg.moments ⟨3000,90⟩ (.blink 1500 400) (.snap 45 200))) == (1200,0,0)
#guard (journey u 90 1000 (Leg.moments ⟨3000,0⟩ (.drive 1000) .body)).2.1 > (journey u 90 1000 (Leg.moments ⟨3000,0⟩ (.drive 1000 800) .body)).2.1
#guard ({} : Optics).issues [⟨"near",⟨0,0,400⟩,0⟩,⟨"far",⟨0,0,9000⟩,40⟩,⟨"high",⟨0,2000,2000⟩,0⟩,⟨"good",⟨0,0,2000⟩,40⟩] == [.near "near" 1834,.small "far" 15,.neck "high"]

end BodyPlayTest
