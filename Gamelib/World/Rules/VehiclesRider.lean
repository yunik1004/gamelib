import Gamelib.World.Rules.VehiclesBoards

/-! A computer rider for boards, bikes, skis and other bodies with tricks.

A rider has the fact `mind` with the name of an entry in the list. It rides through the gates of the fact `course`, like the rule `racers`. The fact `do` of a gate says what to do there: words of a
trick such as `360 flip`, the name of a figure, `grind` for the rail after the gate, `manual`, or `any`, which the rider chooses by the time in the air. The rider gives the orders `go`, `crouch`,
`jump`, `stick`, `pose`, `grind`, `manual` and `pump`, the same as a player. Its errors are the errors of its eye and of its hands.

Limits: it finds the landing by the free fall and does not see a moving landing. It learns nothing from its falls: play a line some times and keep the facts `do` that work. -/

namespace Gamelib.World.Rules.Vehicles
open Blockout (Vec)

/-- A rider. `top` is the speed in m/s of the order `go` with the length one, and `want` the speed that it wants. `judge` is the error of its guess of the time in the air, as a part, and `arms` the
error of its balance. `delay` is the time of its hands in the balance in seconds. It lets a figure go `safe` seconds before the landing. `likes` are the figures that it uses by itself. -/
structure Boarder where
  name : String
  top : Float := 10
  want : Float := 7
  judge : Float := 0.05
  arms : Float := 0.05
  delay : Float := 0.1
  safe : Float := 0.15
  likes : List String := []
  deriving Repr, BEq, Inhabited

/-- What a rider keeps in mind: the next gate, the words of the present trick, the degrees that are left around the own axes, the time of the hop, and the balance that it saw last. -/
structure RideMind where
  who : Id
  gate : Nat := 0
  words : List String := []
  left : Vec := {}
  planned : Bool := false
  ride : String := ""
  since : Float := 0
  lean : Float := 0
  deriving Repr, Inhabited

/-- The seconds until a body in free fall meets something solid. -/
def airTime (w : World) (i : Id) (t : Thing) (most : Float := 4) : Float := Id.run do
  let g := w.pull t.at_
  let mut p := t.at_
  let mut v := t.velocity
  let dt := 0.1
  let under := w.up t.at_
  let low := (t.at_ - t.foot).dot under
  for k in [0:(most/dt).toUInt64.toNat] do
    let q := p + v.scale dt + g.scale (dt*dt/2)
    let d := q - p
    let far := d.length
    if 1e-6 < far then
      if let some s := w.ray (p - under.scale (0.9*low)) (d.scale (1/far)) far fun k => k == i || root w.things k == i then return dt*(k.real + s.way/far)
    p := q
    v := v + g.scale dt
  return most

/-- The degrees of a trick by its words: the turn around the up axis, the flips and the rolls. A number counts the next word, and a number of at least 90 is a turn. -/
def turnsOf (words : List String) : Vec := (words.foldl (init := (({} : Vec),(1 : Float))) fun (v,n) s => match s.toInt? with
  | some k => if 90 ≤ k.natAbs then ({v with z := v.z + k.real},1) else (v,k.real)
  | none => if s == "flip" || s == "flips" then ({v with y := v.y + 360*n},1) else if s == "roll" || s == "rolls" then ({v with x := v.x + 360*n},1) else (v,1)).1

def boarders (list : List Boarder) : Rule (Array RideMind) := .keep "boarders" (fun _ => #[]) fun w old => Id.run do
  let mut out := #[]
  let mut next := #[]
  for h : i in [0:w.things.size] do
    let t := w.things[i]
    if t.gone || t.facts.isEmpty then continue
    let some c := (t.fact? "mind").bind fun n => list.find? (·.name == n) | continue
    let some v := driven w i t | continue
    let u := w.things.getD v default
    let order (o : Order) : Change := .order {o with who := i}
    let mut m := (old.find? (·.who == i)).getD {who := i}
    let gates := (((u.fact? "course").or (t.fact? "course")).map (gatesOf w)).getD #[]
    let gate (k : Nat) : Option Thing := if gates.isEmpty then none else some (nearestGate (gates.getD (k % gates.size) #[]) u.at_).2
    let up := w.up u.at_
    let touches := w.touches.any fun c => (c.a == v || c.b == v) && (w.things.getD (if c.a == v then c.b else c.a) default).solid
    let ground := u.support.isSome || 0 < w.stat v "wheels" || touches
    let gyro := max 1 (w.stat v "gyro")
    let lean := u.level "balance"
    if m.ride != "" then
      -- The hands answer to the balance that they felt a moment ago.
      let (x,_) := shaky (moment w i 0.3)
      let seen := lean + (lean - m.lean)/w.tick*(0.35 - c.delay) + c.arms*x
      let stick := bound (-1) 1 (-3*seen)
      let rail := (u.meter? "balance").isSome
      -- After some time without a rail the hop missed it.
      if w.time < m.since + 1.6 || rail then
        out := out ++ #[order {who := i,verb := m.ride,amount := 1},order {who := i,verb := "stick",aim := if m.ride == "manual" then ⟨0,stick,0⟩ else ⟨stick,0,0⟩}]
      if m.ride == "manual" && m.since + 2 < w.time || (!rail && m.since + 1.6 < w.time) then m := {m with ride := ""}
      next := next.push {m with lean}
      continue
    if ground then
      if m.planned then m := {m with planned := false,words := []}
      if let some g := gate m.gate then
        let speed := max 0.5 u.velocity.length
        -- It comes to the line of the gate early, so that it rides straight at the lip.
        let d := level up (g.at_ - g.frame.ex.scale (max 0 (((g.at_ - u.at_).dot g.frame.ex) - 0.8*speed)) - u.at_)
        let words := ((g.fact? "do").getD "").splitOn " " |>.filter (· != "")
        -- The eye sees the lip a little wrong.
        let (x,_) := shaky (moment w i 2)
        let gap := (g.at_ - u.at_).dot g.frame.ex + x*c.judge*speed
        if !words.isEmpty && gap < 0.7*speed then out := out.push (order {who := i,verb := "crouch"})
        if gap < 0.1*speed then
          if words == ["grind"] || words == ["manual"] then
            m := {m with ride := words.head!,since := w.time}
            if words == ["grind"] then out := out.push (order {who := i,verb := "jump"})
          else if !words.isEmpty then out := out.push (order {who := i,verb := "jump"})
          m := {m with gate := m.gate+1,words}
        out := out ++ #[order {who := i,verb := "go",aim := d.unitOr u.frame.ex |>.scale (bound 0 1 ((c.want + 0.5*(c.want - speed))/c.top))},order {who := i,verb := "pump"}]
    else
      let (x,_) := shaky (moment w i 2)
      let time := airTime w v u*(1 + c.judge*x)
      if !m.planned then
        let words := if m.words != ["any"] then m.words else
          -- As many half turns as surely fit.
          let halves := ((time - c.safe - 0.1)*gyro*0.8/180).floor
          (if 0 < halves then [toString (halves.toUInt64.toNat*180)] else []) ++ c.likes.take 1
        m := {m with planned := true,words,left := turnsOf words}
      let spin := u.frame.dirLocal u.spin
      let k := Angle.degrees w.tick
      -- A flip lifts the nose, so it turns against the second axis.
      let left : Vec := ⟨m.left.x - spin.x*k,m.left.y + spin.y*k,m.left.z - spin.z*k⟩
      m := {m with left}
      let rest := max 0.05 (time - c.safe)
      let part (a : Float) : Float := bound (-1) 1 (a/min rest 0.25/gyro |> fun q => if a.abs < 3 then 0 else q)
      if u.base "tricks" > 0 && (3 < left.length || 0 < left.length) then out := out.push (order {who := i,verb := "stick",aim := ⟨part left.x,part left.y,part left.z⟩})
      if let some pose := m.words.find? fun s => s.toInt?.isNone && !["flip","flips","roll","rolls","any"].contains s then
        if c.safe < time then out := out.push (order {who := i,verb := "pose",what := pose})
    next := next.push {m with lean}
  return (out,next)

end Gamelib.World.Rules.Vehicles
