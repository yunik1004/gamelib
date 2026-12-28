import Gamelib.Simulation.Pitch.Play

/-! Ready parts for a first version: chances that follow ratings, distance and pressure, a use of energy, and shapes. Replace each function that does not fit your game. -/

namespace Gamelib.Pitch

/-- A value between `low` at the rating 0 and `high` at the rating 100. -/
def grade (rating : Nat) (low high : Int) : Int := low+(high-low)*rating/100

namespace Odds

/-- Usual chances. A mean shooter loses half of the greatest chance at the distance `range`. A mean player loses about a third of all passes at the distance `way`, and a ball that is faster than `fast` is hard to take. One opponent at no distance gives full pressure, and at `near` it gives none. -/
def usual (range way : Nat) (fast : Nat := 2000) (near : Nat := 3000) : Odds :=
  let tired (c : Case) : Int := (1000-c.energy)/8
  let hard (c : Case) : Int := (c.speed-fast : Nat)*400/max 1 fast
  {pass := fun c => permille (grade c.who.pass 940 1000-grade c.who.pass 480 180*c.far/max 1 way-c.press*grade c.who.pass 320 80/1000-tired c+c.skill)
   shot := fun c =>
     let top : Int := (((grade c.who.shoot 520 980).toNat*(range*range)/max 1 (range*range+c.far*c.far) : Nat) : Int)
     permille (top-top*c.press*(if c.set then 0 else 1)*35/100000-tired c/2+c.skill)
   control := fun c => permille (grade c.who.touch 820 1000-hard c-tired c/2+c.skill)
   cut := fun c => permille (grade c.who.tackle 150 520-hard c-tired c/2+c.skill)
   block := fun c => permille (grade c.who.tackle 100 350-tired c/2+c.skill)
   save := fun c => permille (grade c.who.keep 450 960-c.far*300/max 1 c.who.reach-hard c-tired c/2+c.skill)
   tackle := fun c => permille (grade c.who.tackle 220 560-grade ((c.foe.map (·.touch)).getD 50) 0 260+(c.press : Int)/8-tired c+c.skill)
   foul := fun c => permille (grade c.who.tackle 90 20)
   near,pressure := fun d n => permille (1000-1000*d/max 1 near+100*((n : Int)-1))}

/-- No player commits a foul. -/
def fair (o : Odds) : Odds := {o with foul := fun _ => 0}

/-- Multiply the chances to win the ball and to commit a foul, in thousandths. -/
def scaled (o : Odds) (tackle : Nat := 1000) (cut : Nat := 1000) (foul : Nat := 1000) (block : Nat := 1000) : Odds :=
  {o with tackle := fun c => o.tackle c*tackle/1000,cut := fun c => o.cut c*cut/1000,foul := fun c => o.foul c*foul/1000,block := fun c => o.block c*block/1000}

/-- Each contact of a player with a free ball succeeds. -/
def sure (o : Odds) : Odds := {o with control := fun _ => 1000}

/-- Chances for a game with a net. A player returns each ball up to the speed `easy` without trouble and no ball that is faster by `fast`. A clean shot is easier near the net: at the distance `deep` a mean player loses a tenth. -/
def rally (easy fast deep way : Nat) (near : Nat := 3000) : Odds :=
  let o := fair (usual 1 way 2000 near)
  {o with
    control := fun c => permille (grade c.who.touch 860 1120-((c.speed-easy : Nat)*1000/max 1 fast : Nat)+c.skill-(1000-c.energy : Nat)/6)
    shot := fun c => permille (grade c.who.shoot 880 1020-(c.press/8 : Nat)-(c.far*100/max 1 deep : Nat)+c.skill-(1000-c.energy : Nat)/8)}

/-- A copy of a player whose ratings are farther from `mid` by `by_` thousandths. -/
def _root_.Gamelib.Pitch.Pro.sharp (p : Pro) (by_ : Nat) (mid : Nat := 50) : Pro :=
  let f (n : Nat) := (between 0 100 (mid+((n : Int)-mid)*by_/1000)).toNat
  {p with pass := f p.pass,shoot := f p.shoot,touch := f p.touch,tackle := f p.tackle,keep := f p.keep}

/-- Make the ratings count more or less. All chances read ratings that are farther from `mid` by `by_` thousandths, so 2000 doubles each difference and 0 removes it. -/
def sharp (o : Odds) (by_ : Nat) (mid : Nat := 50) : Odds :=
  let f (c : Case) : Case := {c with who := c.who.sharp by_ mid,foe := c.foe.map (·.sharp by_ mid)}
  {o with pass := fun c => o.pass (f c),shot := fun c => o.shot (f c),control := fun c => o.control (f c),cut := fun c => o.cut (f c),block := fun c => o.block (f c),save := fun c => o.save (f c),tackle := fun c => o.tackle (f c),foul := fun c => o.foul (f c)}

end Odds

/-- A chance to withstand a hard hit. A mean player withstands about half of the hits that change the speed by `hard`, and hits twice as hard almost never. `touch` of the player and `tackle` of the opponent count. -/
def Contact.sturdy (hard : Nat) (c : Case) : Nat :=
  permille (grade c.who.touch 700 1300-grade ((c.foe.map (·.tackle)).getD 50) 0 200-(400*c.speed/max 1 hard : Nat)-(1000-c.energy : Nat)/8+c.skill)

namespace Stamina

/-- Energy for about `long` ticks at full speed for a mean player. The cost grows with the square of the speed, and a player with little energy runs at 70 percent of the speed. -/
def usual (long : Nat) (boost : Nat := 1000) (pause : Nat := 200) : Stamina :=
  {cost := fun p v => 200000*v*v/1000000*100/max 1 (long*(100+2*p.lungs)),gain := fun p => 100000*(50+p.lungs)/max 1 (500*long)
   speed := fun e => if 500 ≤ e then 1000 else 700+e*600/1000,boost,pause}

end Stamina

/-- A shape from pairs of thousandths: along the field and across it. -/
def shape (l : List (Int × Int)) : Array Spot := (l.map fun (x,y) => ⟨x,y⟩).toArray

/-- Move all players of a tactic along the field, without the first one if there is a keeper. -/
def Tactic.push (t : Tactic) (by_ : Int) (keeper : Bool := true) : Tactic :=
  let move (a : Array Spot) := a.mapIdx fun i p => if keeper && i = 0 then p else ⟨p.x+by_,p.y⟩
  {t with shape := move t.shape,guard := move t.guard}

/-- The same squad with all ratings of the actions moved by `by_`. -/
def Pro.better (p : Pro) (by_ : Int) : Pro :=
  let f (n : Nat) := (between 0 100 (n+by_)).toNat
  {p with pass := f p.pass,shoot := f p.shoot,touch := f p.touch,tackle := f p.tackle,keep := f p.keep}
def Team.better (t : Team) (by_ : Int) : Team := {t with squad := t.squad.map (·.better by_)}
def Team.with_ (t : Team) (tactic : Tactic) : Team := {t with coach := {t.coach with tactic}}
def Team.plays (t : Team) (wits : Wits) : Team := {t with coach := {t.coach with wits}}

end Gamelib.Pitch
