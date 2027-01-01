import Gamelib.World.Rule

/-! Look at a world from outside. A `View` makes pictures, sounds or findings from each state and cannot change the world, because it gives back no world. Views stand side by side like rules: write
`cues ++ camera`. The checks of this folder read a `reel`: the worlds of all ticks of a run. So each check holds for that run only. Play the run again with other seeds and players. A reel is also a
replay: give it to another camera. -/

namespace Gamelib.World

/-- Something that looks at the world in each tick and keeps its own memory `σ`. -/
structure Show.View (σ α : Type) where
  start : World → σ
  look : World → σ → α × σ

/-- Play and keep the world of each tick. The first entry is the world before the first tick. -/
def reel (r : Rule σ) (w : World) (ticks : Nat) (stop : World → Bool := fun _ => false) : Array World := Id.run do
  let mut w := if w.steps == 0 then w.ready else w
  let mut s := r.start w
  let mut out := #[w]
  for _ in [0:ticks] do
    if stop w then break
    (w,s) := step r w s
    out := out.push w
  return out

namespace Show

instance : HAppend (View σ α) (View τ β) (View (σ × τ) (α × β)) := ⟨fun a b =>
  ⟨fun w => (a.start w,b.start w),fun w (s,t) => let (x,s) := a.look w s; let (y,t) := b.look w t; ((x,y),s,t)⟩⟩

/-- A view without a memory. -/
def View.of (look : World → α) : View Unit α := ⟨fun _ => (),fun w _ => (look w,())⟩

/-- What a view shows over a reel, one entry for each world. -/
def View.over (v : View σ α) (reel : Array World) : Array α := match reel[0]? with
  | none => #[]
  | some w => (reel.foldl (fun (out,s) w => let (a,s) := v.look w s; (out.push a,s)) (#[],v.start w)).1

/-- A view shows as many pictures as the reel has worlds. -/
theorem View.over_size (v : View σ α) (reel : Array World) : (v.over reel).size = reel.size := by
  have go (l : List World) (out : Array α) (s : σ) :
      (l.foldl (fun (x : Array α × σ) w => let (a,s) := v.look w x.2; (x.1.push a,s)) (out,s)).1.size = out.size + l.length := by
    induction l generalizing out s with
    | nil => simp
    | cons w l ih => simp only [List.foldl_cons,ih,Array.size_push,List.length_cons]; omega
  unfold View.over
  split
  · rename_i h; simp at h; simp [h]
  · rw [← Array.foldl_toList,go]; simp

/-- All events of a reel with their times. -/
def happened (reel : Array World) : Array (Float × Event) := reel.flatMap fun w => w.events.map (w.time,·)

/-- No solid thing stands on the straight way between two places. `skip` leaves things out. -/
def clear (w : World) (a b : Blockout.Vec) (skip : Id → Bool := fun _ => false) : Bool :=
  let d := b - a
  let n := d.length
  n < 1e-6 || (w.ray a (d.scale (1/n)) n skip).isNone

/-- A question to one thing that the tables of the world answer. Cues, animations and contexts use it, so a game writes them as data. Parts of a meter go from 0 to 1. -/
inductive State where
  /-- The stat is at least this value, with all marks. -/
  | stat (name : String) (least : Float := 1e-9)
  | under (stat : String) (most : Float)
  /-- The part of a meter lies between two values. -/
  | meter (name : String) (low : Float := 0) (high : Float := 1)
  | fact (name value : String)
  | good (name : String)
  | kind (name : String)
  | side (name : String)
  | order (verb : String) (what : String := "")
  /-- The speed relative to what carries the thing, in meters per second. -/
  | speed (least : Float) (most : Float := 1e9)
  /-- The speed up, or down if the numbers are below zero. -/
  | climb (least most : Float)
  | stands
  /-- It is fixed to another thing. -/
  | fixed
  | inside (area : String)
  /-- It did something in the last tick, or something happened to it. `what` is a pattern of `fits`. -/
  | did (event : String) (what : String := "")
  | got (event : String) (what : String := "")
  | no (a : State)
  | both (a b : State)
  | any (a b : State)
  deriving Repr, BEq, Inhabited

/-- The velocity of a thing relative to what carries it. -/
def motion (t : Thing) : Blockout.Vec := t.velocity - match t.support with | some s => s.velocity | none => {}

/-- The text fits. An empty pattern takes each text, and a star at the end takes each text with this start, for example `phase=*`. -/
def fits (pattern what : String) : Bool := pattern == "" || what == pattern || (pattern.endsWith "*" && what.startsWith (pattern.dropEnd 1).toString)

/-- The event has this kind, and its text fits. -/
def says (e : Event) (kind what : String) : Bool := e.kind == kind && fits what e.what

/-- The state holds for this thing. -/
def State.holds (w : World) (i : Id) (t : Thing) : State → Bool
  | .stat n x => x ≤ w.stat i n
  | .under n x => w.stat i n 1 ≤ x
  | .meter n a b => (t.meter? n).any fun m => let k := (m.value - m.least)/max 1e-9 (m.most - m.least); a ≤ k && k ≤ b
  | .fact n v => t.fact? n == some v
  | .good n => 0 < t.count n
  | .kind n => t.kind == n
  | .side n => t.side == n
  | .order v x => w.orders.any fun o => o.who == i && o.verb == v && fits x o.what
  | .speed a b => let v := (motion t).length; a ≤ v && v ≤ b
  | .climb a b => let v := (motion t).dot (w.up t.at_); a ≤ v && v ≤ b
  | .stands => t.support.isSome
  | .fixed => t.on.isSome
  | .inside a => !(w.areasAt a t.at_).isEmpty
  | .did k x => w.events.any fun e => e.who == some i && says e k x
  | .got k x => w.events.any fun e => e.whom == some i && says e k x
  | .no a => !a.holds w i t
  | .both a b => a.holds w i t && b.holds w i t
  | .any a b => a.holds w i t || b.holds w i t

end Show
end Gamelib.World
