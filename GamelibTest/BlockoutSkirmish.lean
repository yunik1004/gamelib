import Gamelib.Space.Blockout.Skirmish

/-! Ways, first contacts, bombs and shots of two teams on small maps. -/
namespace GamelibTest.BlockoutSkirmish
open Gamelib Blockout Blockout.Skirmish

private def near (a b : Float) (e : Float := 0.05) : Bool := (a-b).abs < e
private def field (more : List Solid := []) : Blockout := {runner := {speed := 5}, solids := (.box "ground" ⟨0,0,-0.5⟩ ⟨60,24,1⟩ :: more).toArray}

/-! ## Ways -/

/-- A wall of ten centimeters between two rows of places. -/
private def thin : Nav := (field [.box "wall" ⟨0.5,-2,1.5⟩ ⟨0.1,16,3⟩]).nav {} 9
-- The places on both sides belong to the map, but nobody steps through the wall.
#guard thin.floor.contains (0,0) && thin.floor.contains (1,0) && !(thin.links (0,0)).contains (1,0) && !(thin.links (1,0)).contains (0,0)
#guard ((thin.field (1,0))[((0,0) : Int × Int)]?).any (10 < ·)
#guard ((thin.meters (1,0))[((0,0) : Int × Int)]?).any (10 < ·)

private def open_ : Nav := (field).nav {} 9
#guard ((open_.meters (3,3))[((0,0) : Int × Int)]?).any (near · (3*2.0.sqrt))
#guard ((open_.meters (3,1))[((0,0) : Int × Int)]?).any (near · (2+2.0.sqrt))
#guard open_.toward (open_.meters (3,3)) (0,0) == (1,1) && open_.toward (open_.meters (3,3)) (3,3) == (3,3)
#guard (open_.meters (99,0)).isEmpty && open_.toward ∅ (2,2) == (2,2)
#guard (open_.meters (0,0) 2)[((2,0) : Int × Int)]?.isSome && (open_.meters (0,0) 2)[((3,0) : Int × Int)]?.isNone
/-- A walker does not cut the corner of a solid. -/
private def corner : Nav := (field [.box "crate" ⟨1,0,1⟩ ⟨0.6,0.6,2⟩]).nav {} 6
#guard corner.floor.contains (1,1) && !corner.floor.contains (1,0) && !(corner.steps (0,0)).any (·.1 == (1,1))
#guard Nav.pair (1,2) (3,4) != Nav.pair (3,4) (1,2) && Nav.pair (-1,0) (0,0) != Nav.pair (1,0) (0,0)

/-! ## Guns -/

private def gun : Gun := {name := "gun", damage := 40, every := 0.5, hit := 0.8, near := 10, far := 50, moving := 0.5}
#guard near (gun.chance 5 false) 0.8 && near (gun.chance 10 false) 0.8 && near (gun.chance 5 true) 0.4 && gun.chance 50 false == 0
#guard gun.chance 30 false < gun.chance 20 false
private def blank : Gun := {gun with hit := 0}

/-! ## Rounds -/

private def store : Zone := ⟨⟨0,0,1⟩,⟨6,6,3⟩⟩
private def man (x y : Float) (to : Vec) (g : Gun := gun) : Soldier := {start := ⟨x,y,0⟩, stops := [(to,99)], gun := g}
private def duel (attack defend : List Soldier) (more : List Solid := []) : Skirmish := {level := field more, sites := #[store], attack, defend, radius := 60}
private def one (m : Skirmish) (seed : Nat := 1) : Bout := (m.play m.ground (.ofSeed seed)).1

/-- Nobody can hit. The defender stays behind a wall and never hears a call, so the fuse ends. -/
private def quiet : Skirmish := {duel [man (-20) 0 {} blank] [man 20 0 ⟨20,0,0⟩ blank] [.box "wall" ⟨10,0,2⟩ ⟨2,24,4⟩] with scatter := 0}
-- The way to the store has 17 meters, the plant takes three seconds, and the fuse takes forty.
#guard (one quiet).attack && ((one quiet).plant).any fun (s,t) => s == 0 && 6 < t && t < 7.5
#guard near (one quiet).time (((one quiet).plant.map (·.2)).getD 0 + 40) 0.2 && (one quiet).contact.isNone && (one quiet).deaths.isEmpty
-- The wall leaves no way for the defender. The map holds only places that the first attacker reaches.
#guard quiet.issues == [.lost 1 0,.unreachable 0]
#guard (quiet.arrivals).any fun (_,a,d) => a.isSome && d.isNone
/-- With a free way the defender comes and defuses, because nobody can hit. A sight holds a player only with a gun that can hit. -/
private def reached : Skirmish := {duel [man (-20) 0 {} blank] [man 20 0 ⟨20,0,0⟩ blank] with scatter := 0}
#guard reached.issues == [] && !(one reached).attack && (one reached).plant.isSome && (one reached).deaths.isEmpty
#guard (one {reached with defuse := 41}).attack
-- Without a plant the time ends the round.
#guard !(one {quiet with time := 5}).attack && near (one {quiet with time := 5}).time 5 0.15 && (one {quiet with time := 5}).plant.isNone
-- A team without players loses at once.
#guard !(one (duel [] [man 20 0 {}])).attack && (one (duel [man 20 0 {}] [])).attack
#guard (duel [] [man 20 0 {}]).issues.contains .badNumbers

/-- Equal teams on an open field. -/
private def even : Skirmish := duel ((List.range 3).map fun i => man (-20) (i.toFloat*2) {}) ((List.range 3).map fun i => man 20 (i.toFloat*2) ⟨12,i.toFloat*2,0⟩)
#guard even.issues == []
#guard (even.bouts 5).map (·.time) == (even.bouts 5).map (·.time) && ((even.bouts 6).drop 1).map (·.time) == (even.bouts 5 1).map (·.time)
-- Known ways and lines of sight do not change a round.
#guard let (l,g) := even.series even.ground 5; l.map (·.time) == ((even.series g 5).1).map (·.time)
-- More health, armor or a better gun helps the attackers.
private def with_ (f : Soldier → Soldier) : Rat := rate ({even with attack := even.attack.map f}.bouts 100)
#guard with_ id < with_ ({· with health := 200}) && with_ id < with_ ({· with armor := 0.5}) && with_ ({· with gun := blank}) == 0
#guard 9/10 < with_ ({· with health := 1000})
#guard rate [] == 0

/-- Three attackers wait next to the north store and shoot only eight meters far. The south store is nearer than 25 m too and is the first one of the list. -/
private def feint (y : Float) : Skirmish :=
  let short := {gun with hit := 1, near := 6, far := 8}
  {duel ((List.range 3).map fun i => man (-5) (y+i.toFloat-1) ⟨-5,y+i.toFloat-1,0⟩ short) [man 25 0 ⟨25,0,0⟩ blank] with
    sites := #[⟨⟨0,-8,1⟩,⟨6,6,3⟩⟩,⟨⟨0,8,1⟩,⟨6,6,3⟩⟩], time := 40, scatter := 0, help := 0}
-- The alarm names the nearest store, so the defender dies at the crowd and not at the other store. The own place lies more than `post` meters away,
-- so the defender goes on to the store and does not turn back.
#guard ((one (feint 8)).deaths).any fun (_,p,attack) => !attack && 3 < p.y
#guard ((one (feint (-8))).deaths).any fun (_,p,attack) => !attack && p.y < -3
-- Without a crowd there is no alarm, and the defender stays.
#guard (one {feint 8 with crowd := 4}).deaths.isEmpty

/-! ## Contacts and smoke -/

private def lane (smokes : List Smoke := []) : Skirmish := {duel [man (-20) 0 {}] [man 20 0 {}] [.box "north" ⟨0,7,2⟩ ⟨20,10,4⟩,.box "south" ⟨0,-7,2⟩ ⟨20,10,4⟩] with smokes, scatter := 0}
#guard ((lane).contact?).any fun (t,_,_) => near t 0
/-- A smoke that fills the lane delays the contact. -/
private def fog : Smoke := {at_ := ⟨0,0,1⟩, radius := 3, from_ := 0, until_ := 30}
#guard ((lane [fog]).contact?).all fun (t,_,_) => 1 < t
#guard ((lane [{fog with until_ := 0}]).contact?).any fun (t,_,_) => near t 0
#guard ((one (lane [fog])).contact).all fun t => ((one (lane)).contact).any (· < t)
#guard ((lane).rotation 0 0) == some 0 && ((lane).rotation 0 1).isNone

/-! ## Wrong rounds -/

#guard {even with attack := [man (-20) 0 ⟨0,200,0⟩]}.issues == [.lost 0 0]
#guard [{gun with every := 0},{gun with hit := 1.5},{gun with near := 60},{gun with damage := 0/0}].all fun g =>
  {even with attack := [man (-20) 0 {} g]}.issues == [.badNumbers]
#guard {even with fuse := 0}.issues == [.badNumbers]

/-! ## Places of the defenders -/

/-- One defender who starts at a useless place. The search never makes the strongest plan stronger. -/
private def guard_ : Skirmish := duel [man (-20) 0 {}] [man 20 0 ⟨28,10,0⟩]
private def plans : List Raid := [⟨"run",guard_.attack,[]⟩,⟨"fog",guard_.attack,[fog]⟩]
private def found := guard_.posts plans 3 8 30
#guard found.1.length == 1 && found.2.length == 2
#guard found.2.foldl max 0 ≤ (plans.map fun r => rate ((guard_.raided r).bouts 30)).foldl max 0
#guard (guard_.posts plans 0 8 30).1.map (·.x) == [28]
end GamelibTest.BlockoutSkirmish
