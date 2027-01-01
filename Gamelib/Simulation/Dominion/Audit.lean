import Gamelib.Logic.Unlock
import Gamelib.Simulation.Dominion.Minds
import Gamelib.Verification.Balance.Sample
import Gamelib.Verification.Balance.Stages

/-! Checks of a `Dominion`: mistakes in the data, samples of many games, and the usual faults of the genre. These are a leader who cannot lose any more, a plan or a goal that beats all others,
things that nobody needs, unequal
starts, treaties that end all wars, a power that is out and waits, and turns with too many decisions. -/

namespace Gamelib.Dominion
open Lab (Player)

/-! ## The data -/

/-- A mistake in the data of a design. -/
inductive Issue where
  /-- A name that no list has. `inside` tells where it is written. -/
  | unknown (inside name : String)
  | repeated (list name : String)
  /-- No order of research reaches the technology. -/
  | blocked (tech : String)
  /-- The technology opens nothing and gives nothing. -/
  | empty (tech : String)
  /-- The building gives nothing and no goal is named that reads it. -/
  | useless (building : String)
  /-- The map can give no such find, or no such ground. -/
  | absent (name : String)
  | range (what : String)
  deriving Repr, DecidableEq, Inhabited

/-- All problems in the data. `read` names buildings that only the goals or the functions of the design use. -/
def issues (d : Dominion) (read : List String := []) : List Issue :=
  let r := d.rules
  let techs := r.techs.map (·.name)
  let look (l : List String) (inside name : String) : List Issue := if name == "" || l.contains name then [] else [.unknown inside name]
  let twice (list : String) (l : List String) : List Issue := (l.filter fun s => 1 < l.count s).eraseDups.map (.repeated list)
  let grounds := r.terrains.map (·.name)
  let finds := r.resources.map (·.name)
  let made := ((List.range 20).flatMap fun h => (List.range 20).map fun w => d.shape.ground (h*50+25) (w*50+25)).eraseDups
  let opens (t : String) : Bool := r.terrains.any (·.tech == t) || r.resources.any (·.tech == t) || r.buildings.any (·.tech == t) || r.troops.any (·.tech == t) || r.techs.any (·.needs.contains t)
  let known := Unlock.closure (r.techs.map fun t => ⟨t.needs,t.name⟩) []
  (r.terrains.flatMap fun x => look techs x.name x.tech) ++
  (r.resources.flatMap fun x => look techs x.name x.tech ++ x.on.flatMap (look grounds x.name)) ++
  (r.buildings.flatMap fun x => look techs x.name x.tech ++ look (r.buildings.map (·.name)) x.name x.after ++
    match x.place with | some (.terrain s) => look grounds x.name s | some (.find s) => look finds x.name s | _ => []) ++
  (r.techs.flatMap fun x => x.needs.flatMap (look techs x.name)) ++
  (r.troops.flatMap fun x => look techs x.name x.tech ++ look finds x.name x.uses ++ x.versus.flatMap fun (s,_) => look (r.troops.map (·.tag)) x.name s) ++
  r.kit.flatMap (look (r.troops.map (·.name)) "kit") ++ made.flatMap (look grounds "ground") ++
  twice "terrains" grounds ++ twice "resources" finds ++ twice "buildings" (r.buildings.map (·.name)) ++ twice "techs" techs ++ twice "troops" (r.troops.map (·.name)) ++
    twice "traits" (r.traits.map (·.name)) ++ twice "goals" (d.goals.map (·.name)) ++
  ((techs.filter (!known.contains ·)).map .blocked) ++
  ((r.techs.filter fun t => !opens t.name && t.gain = {} && t.rate = {} && t.joy = 0 && t.might = 0).map (.empty ·.name)) ++
  ((r.buildings.filter fun x => x.gain = {} && x.rate = {} && x.joy = 0 && x.guard = 0 && !read.contains x.name && !r.buildings.any (·.after == x.name)).map (.useless ·.name)) ++
  ((grounds.filter (!made.contains ·)).map .absent) ++ ((r.resources.filter fun x => x.near+x.far = 0 || !x.on.any made.contains).map (.absent ·.name)) ++
  (if d.seats < 2 then [.range "seats"] else []) ++ (if d.limit = 0 then [.range "limit"] else []) ++ (if r.town.reach = 0 || 3 < r.town.reach then [.range "reach"] else []) ++
    (if r.town.gap = 0 then [.range "gap"] else []) ++
  (if d.goals.isEmpty then [.range "goals"] else []) ++ (if r.war.luck.2 < r.war.luck.1 then [.range "luck"] else []) ++ (if r.focuses.isEmpty then [.range "focuses"] else []) ++
  (r.techs.filter (·.cost = 0)).map (.range ·.name) ++ (r.buildings.filter (·.cost = 0)).map (.range ·.name) ++ (r.troops.filter fun x => x.cost = 0 || x.reach = 0 || 3 < x.reach ||
    (x.moves = 0)).map (.range ·.name)

/-! ## Games -/

/-- What stays of a game. The lists have one entry for each seat. `who` is the number of the player on the seat. -/
structure Tale where
  who : Array Nat
  winner : Nat
  goal : Option Nat
  turns : Nat
  scores : Array Int
  known : Array (Array Bool)
  towns : Array Nat
  log : Log
  deriving Repr, Inhabited

/-- The record of a finished game. -/
def Tale.of (who : Array Nat) (w : World) : Tale :=
  let v := w.won.getD ⟨0,none⟩
  {who,winner := v.winner,goal := v.goal,turns := w.turn-1,scores := w.scores,known := w.powers.map (·.known),towns := (Array.range w.powers.size).map w.townCount,log := w.log}

/-- Play the seeds from `first` on. `seating k` tells for game `k` which player of `make` sits on each seat. A seed without a map gives no tale, see `Shape.failing`. -/
def tales (make : Unit → Game) (players : Game → Array (Player View (List Order))) (seating : Nat → Array Nat) (runs : Nat) (first : Nat := 0) (tasks : Nat := 8) : List Tale :=
  (Lab.sweepWith runs (fun _ => let g := make (); (g,players g)) (fun (g,l) k =>
    let who := seating k
    (g.play (who.map fun i => l.getD i {choose := fun _ m => (some [],m)}) (first+k)).map (Tale.of who)) tasks).filterMap id
/-- Each player takes each seat in turn. -/
def turnabout (seats players : Nat) (k : Nat) : Array Nat := (Array.range seats).map fun s => (s+k)%max 1 players

/-- Seeds that give no map. -/
def Shape.failing (s : Shape) (b : Book) (from_ count : Nat) : List Nat := (List.range' from_ count).filter fun k => (s.first? b k).isNone

namespace Tale
/-- The percent of its games that a player won. A player on several seats counts for each of them. -/
def wins (l : List Tale) (player : Nat) : Rat :=
  let games := (l.map fun t => t.who.countP (· = player)).sum
  100*(l.countP fun t => t.who.getD t.winner 999 = player : Nat)/(max 1 games : Nat)
/-- The percent of the games that a seat won. -/
def seatWins (l : List Tale) (seat : Nat) : Rat := 100*(l.countP (·.winner = seat) : Nat)/(max 1 l.length : Nat)
/-- The percent of the games that a goal ended. `none` is the limit. -/
def ends (l : List Tale) (goal : Option Nat) : Rat := 100*(l.countP (·.goal = goal) : Nat)/(max 1 l.length : Nat)
/-- The seat with the best score at `num/den` of the game, if only one has it. -/
def leader? (t : Tale) (num den : Nat) : Option Nat :=
  let row := t.log.course.getD (t.log.course.size*num/max 1 den) #[]
  let best := row.foldl max 0
  if row.countP (· = best) = 1 then row.findIdx? (· = best) else none
/-- The percent of the games in which the leader at `num/den` of the time won in the end. A fair share is 100 divided by the seats. Near 100, the rest of the game decides nothing. -/
def runaway (l : List Tale) (num : Nat := 1) (den : Nat := 3) : Rat :=
  let rows := l.filterMap fun t => (t.leader? num den).map (· = t.winner)
  100*(rows.countP id : Nat)/(max 1 rows.length : Nat)
/-- The turns that powers without a town waited for the end or for their return. One entry for each fall. -/
def waits (l : List Tale) : List Nat := l.flatMap fun t => t.log.falls.toList.map fun (i,n) =>
  let back := (t.log.returns.toList.filter fun (j,m) => j = i && n ≤ m).foldl (fun s (_,m) => min s m) t.turns
  back-n
/-- The decisions of one player in the turns from `from_` to `to` percent of the game, as a mean for each turn. -/
def busy (l : List Tale) (from_ to : Nat) : Rat :=
  let rows := l.flatMap fun t => t.log.decisions.toList.map fun d => d.extract (t.turns*from_/100) (t.turns*to/100)
  ((rows.map fun d => d.foldl (·+·) 0).sum : Nat)/(max 1 (rows.map (·.size)).sum : Nat)
/-- The decisions of one player in a whole game, as a mean. -/
def decisions (l : List Tale) : Rat :=
  let rows := l.flatMap fun t => t.log.decisions.toList.map fun d => d.foldl (·+·) 0
  (rows.sum : Nat)/(max 1 rows.length : Nat)
/-- The mean of a number over the games. -/
def mean (l : List Tale) (f : Tale → Nat) : Rat := ((l.map f).sum : Nat)/(max 1 l.length : Nat)
/-- The percent of the wars that changed the owner of a town. `shielded` takes only wars against a power with a league. -/
def fruitful (l : List Tale) (shielded : Option Bool := none) : Rat :=
  let wars := (l.flatMap (·.log.wars.toList)).filter fun w => shielded.all (· = w.shielded)
  100*(wars.countP (0 < ·.taken) : Nat)/(max 1 wars.length : Nat)
/-- The attacker got a town, coin or a vow, or the target lost a goal that it held during the war. -/
def _root_.Gamelib.Dominion.WarNote.reached (w : WarNote) : Bool := 0 < w.taken || 0 < w.coin || w.vow || w.broke
/-- The target got a town, coin or a vow from the attacker. -/
def _root_.Gamelib.Dominion.WarNote.turned (w : WarNote) : Bool := 0 < w.lost || w.coin < 0 || w.knelt
/-- The percent of the declared wars that reached an aim of the attacker, also of those that still ran at the end of the game. A war of somebody who was called to help does not count. -/
def purpose (l : List Tale) : Rat :=
  let wars := (l.flatMap (·.log.wars.toList)).filter (!·.called)
  100*(wars.countP (·.reached) : Nat)/(max 1 wars.length : Nat)
/-- The percent of the declared wars with an end that gave nothing to either side. Wars that still ran at the end of the game do not count. -/
def hollow (l : List Tale) : Rat :=
  let wars := (l.flatMap (·.log.wars.toList)).filter fun w => !w.called && w.stop.isSome
  100*(wars.countP (fun w => !w.reached && !w.turned) : Nat)/(max 1 wars.length : Nat)
/-- The percent of the seats that made a building, raised a troop or learned a technology at least one time. -/
def used (l : List Tale) (count : Tale → Nat → Nat) : Rat :=
  let rows := l.flatMap fun t => (List.range t.who.size).map (count t)
  100*(rows.countP (0 < ·) : Nat)/(max 1 rows.length : Nat)
/-- `used` for a building by its number. -/
def usedBuilding (l : List Tale) (k : Nat) : Rat := used l fun t i => (t.log.built.getD i #[]).getD k 0
/-- `used` for a kind of troop. Troops of the kit do not count. -/
def usedTroop (l : List Tale) (k : Nat) : Rat := used l fun t i => (t.log.raised.getD i #[]).getD k 0
/-- `used` for a technology. -/
def usedTech (l : List Tale) (k : Nat) : Rat := used l fun t i => if (t.known.getD i #[]).getD k false then 1 else 0
/-- The mean percent of all points that a player has at the end. It moves less by chance than the wins. -/
def share (l : List Tale) (player : Nat) : Rat :=
  let rows := l.flatMap fun t => (List.range t.who.size).filterMap fun i => if t.who.getD i 999 = player then some (100*(t.scores.getD i 0 : Rat)/(max 1 (t.scores.foldl (·+·) 0) : Int)) else none
  rows.sum/(max 1 rows.length : Nat)
end Tale

end Gamelib.Dominion
