import Gamelib.Space.Blockout.Limits

namespace GamelibTest.BlockoutLimits
open Gamelib Blockout

def box (name : String) (x0 x1 z0 z1 : Float) : Solid :=
  {name, shape := .box ⟨x1-x0,4,z1-z0⟩, at_ := ⟨(x0+x1)/2,0,(z0+z1)/2⟩}
def west := box "west" (-6) 6 (-3) 0
def east (x : Float) := box "east" x (x+10) (-3) 0
def course (solids : List Solid) (goal : Float) : Trail :=
  {level := {solids := solids.toArray,floor := -2}, start := {}, finish := ⟨⟨goal,0,1⟩,⟨4,4,3⟩⟩}
def part (x1 : Float) (z1 : Float := 7) (cell : Float := 0.5) : Region := {low := ⟨-20,0,-3⟩, high := ⟨x1,0,z1⟩, cell}

/-! ## Gaps and walls. A jump crosses less than six meters and rises 1.4 meters. -/
-- The limits are wider than the jump, so a gap of eight meters stays open.
#guard (course [west,east 16] 20).barred (part 28)
#guard (course [west,east 14] 18).bars (part 26) matches .open_ _
#guard (course [west,east 9] 13).bars (part 21) matches .open_ _
#guard (course [west,east 6,box "wall" 8 10 0 4] 13).barred (part 18)
#guard (course [west,east 6,box "wall" 8 10 0 1] 13).bars (part 18) matches .open_ _
-- Something to jump from opens the wall: a ferry, a spring, an enemy or a platform that breaks.
def ferry : Solid := {box "ferry" 6 9 (-0.4) 0 with drive := .path #[{},⟨7,0,0⟩] 8}
#guard (course [west,east 16,ferry] 20).bars (part 28) matches .open_ _
def wall : List Solid := [west,east 6,box "wall" 8 10 0 4]
#guard (course ({box "spring" 5 7 0 0.3 with launch := 13} :: wall) 13).bars (part 18 10) matches .open_ _
#guard (course ({name := "bug",shape := .ball 0.5,at_ := ⟨5,0,0.5⟩,hurts := true,launch := 12} :: wall) 13).bars (part 18 10) matches .open_ _
-- An enemy that stands still blocks nobody, because a stomp removes it.
def guard_ (life : Bool) : Solid := {box "guard" 8 10 0 4 with hurts := true,launch := if life then 0.1 else 0}
#guard (course [west,east 6,guard_ true] 13).bars (part 18) matches .open_ _
#guard (course [west,east 6,{guard_ false with shape := .box ⟨2,4,8⟩,at_ := ⟨9,0,4⟩}] 13).barred (part 18 13)
-- A door that a key opens stays open in the proof until `shut` keeps it closed.
def door : List Solid := [west,east 6,{box "door" 8 10 0 4 with needs := ["key"]}]
#guard (course door 13).bars (part 18) matches .open_ _
#guard ((course door 13).shut ["door"]).barred (part 18)

/-! ## Hits, solids that turn and warps -/
def cactus : Solid := {box "cactus" 6.5 7.5 0 1 with hurts := true}
-- A hit at the foot of a wall helps, but not over a wall of eight meters.
#guard (course [west,east 6,cactus,box "wall" 8 10 0 8] 13).barred (part 18 13)
def bruised : Trail := course [west,{box "thorns" 2 2.5 0 6 with hurts := true}] 18
#guard 0 < (bruised.replay (mash 1 60)).player.hits
#guard bruised.barred (part 26)
/-- The limits without hits do not contain the runs with hits. -/
def numb (e : Envelope) : Envelope := {e with danger := fun _ => false}
#guard (bruised.limits (part 26)).toOption.any fun e => (List.range 6).any fun k => (bruised.strays (part 26) (numb e) (mash k 60)).isSome
-- A seesaw and a turning bar help over a low wall and not over a high one.
def seesaw : Solid := {box "seesaw" 2 6 0.4 0.6 with drive := .hinge 80 ⟨0,1,0⟩ 15 0}
def bar : Solid := {box "bar" 2 6 0.4 0.6 with drive := .spin ⟨0,1,0⟩ 60}
def over (top : Float) (s : Solid) : Trail := course [west,east 6,s,box "wall" 8 10 0 top] 13
#guard [seesaw,bar].all fun s => (over 2 s).bars (part 18 10) matches .open_ _
#guard (over 10 bar).barred (part 18 18)
-- The limits of a seesaw are wide, because the player can jump onto its end. Runs stay within them.
#guard ((over 4 seesaw).limits (part 18 10)).toOption.any fun e => (List.range 10).all fun k => ((over 4 seesaw).strays (part 18 10) e (mash k 60)).isNone
#guard (over 12 {seesaw with cap := some 3}).barred (part 18 20)
-- A solid with weight needs a greatest speed and a pen. Then it helps over a low wall and not over a high one.
def rock_ : Solid := {name := "rock",shape := .ball 0.6,at_ := ⟨2,0,0.6⟩,drive := .free 10 5,cap := some 3,pen := some ⟨⟨2,0,1⟩,⟨6,4,3⟩⟩}
#guard (over 4 rock_).bars (part 18 12) matches .open_ _
#guard (over 18 rock_).barred {part 18 28 with low := ⟨-60,0,-3⟩}
#guard [{rock_ with cap := none},{rock_ with pen := none}].all fun s => (over 18 s).bars (part 18 28) == .unbounded (.solid "rock")
-- A pipe continues the search at its target. It opens a way only if its target lies near the goal.
def pipe (x : Float) : Solid := {box "pipe" 2 3 0 1 with kind := .warp ⟨x,0,0⟩}
#guard (course [west,east 16,pipe 18] 22).bars (part 30) matches .open_ _
#guard (course [west,east 16,pipe (-3)] 20).barred (part 28)
-- Nobody stands on a solid that players carry, so a shell does not help over the wall.
#guard (course [west,east 6,{name := "shell",shape := .ball 0.35,at_ := ⟨3,0,0.35⟩,drive := .free 5 1000,toss := some 12},box "wall" 8 10 0 4] 13).barred (part 18)

/-! ## Answers that prove nothing -/
#guard {course [west] 18 with start := ⟨0,0,4⟩}.bars (part 26) == .unbounded .start
#guard (course [west,{name := "rock",shape := .ball 1,at_ := ⟨2,0,1⟩,drive := .free 10 5}] 18).bars (part 26) == .unbounded (.solid "rock")
#guard (course [west,{name := "wings",shape := .ball 0.3,at_ := ⟨2,0,1⟩,kind := .item 0 3}] 18).bars (part 26) == .unbounded (.solid "wings")
-- A movement that leaves the region counts as a way, also through its bottom.
#guard (course [west,east 16] 20).bars {part 26 with low := ⟨-4,0,-3⟩} matches .open_ _
#guard (course [west,east 16] 20).bars {part 26 with low := ⟨-20,0,-1⟩} matches .open_ _

/-! ## Comparison with the engine -/
def slow := course [west,east 14] 18
def fast : Trail := {slow with level := {slow.level with runner := {speed := 9}}}
def strays (c : Trail) : List Bool := match slow.limits (part 26) with
  | .ok e => (List.range 6).map fun k => (c.strays (part 26) e (mash k 30)).isSome
  | .error _ => []
#guard strays slow == List.replicate 6 false
#guard (strays fast).any id
#guard mash 1 5 != mash 2 5 && (mash 1 5).length == 5
#guard (mash 1 20).all fun h => h.input.move.y.abs < 1e-9

/-- For the guarded engine this is a theorem about all inputs, not a sample of runs. -/
example (e : Envelope) (h : slow.closes (part 26) e = .proved) (stand : (Guarded.rest (part 26) e slow.start).isEmpty = false)
    (inputs : List Input) : slow.escapes (part 26) ((part 26).key (Guarded.run slow (part 26) e inputs).player.at_) = false :=
  Guarded.never_escapes slow (part 26) e h stand inputs
/-- The guard sends a player who is too fast back to the start. -/
def held (c : Trail) (k : Nat) : Bool := match slow.limits (part 26) with
  | .ok e => (Guarded.run c (part 26) e ((mash k 30).flatMap fun h => List.replicate h.steps h.input)).broken.isSome
  | .error _ => false
#guard (List.range 6).any (held fast) && !(List.range 6).any (held slow)

/-! ## Height on open land -/
def field := box "field" (-40) 40 (-1) 0
def rock := box "rock" 10 14 0 6
def ring (z0 z1 : Float) : Solid := {name := "ring",shape := .cylinder 5 (z1-z0),at_ := ⟨-20,0,(z0+z1)/2⟩}
def land (more : List Solid) : Trek :=
  {level := {solids := #[field,rock] ++ more.toArray}, smooth := ["ring"]}
def ground : Solid := {name := "land",shape := .ground 4 20 20 fun _ _ => 0,at_ := ⟨-60,-40,0⟩}
#guard (land [ground]).ascent.any fun a => 26000 < a.ceiling && a.ceiling < 75000
#guard (land [ground,ring (-2) 80]).sealed "ring"
#guard !(land [ground,ring (-2) 25]).sealed "ring" && !(land [ground,ring 1 80]).sealed "ring"
#guard !{land [ground,ring (-2) 80] with smooth := []}.sealed "ring" && !(land [ground]).sealed "ring"
#guard (land [{box "spring" 0 1 0 1 with launch := 9}]).ascent.isNone
#guard (land []).ascent.any fun a => (List.range 3).all fun k => (land []).obeys a ⟨9,0,0⟩ k 10

/-! ## Cliffs on foot -/
def cliff (top : Float) (more : List Solid := []) : Trek :=
  {level := {solids := #[ground,box "cliff" 0 10 (-1) top] ++ more.toArray},glider := false}
#guard (cliff 40).steep? "cliff" == some true
#guard (cliff 12).steep? "cliff" == some false
-- A ledge halfway lets the player rest, but only near the cliff.
#guard (cliff 40 [box "ledge" (-3) (-1) 19 20]).steep? "cliff" == some false
#guard (cliff 40 [{box "hut" 0 10 0 20 with at_ := ⟨5,1000,10⟩}]).steep? "cliff" == some true
-- The check does not apply to a glider or to an unknown solid.
#guard {cliff 40 with glider := true}.steep? "cliff" == none && (cliff 40).steep? "tower" == none
#guard !(land []).obeys {ground := 0,wind := 0,climb := 0,hop := 0} ⟨9,0,0⟩ 0 10
end GamelibTest.BlockoutLimits
