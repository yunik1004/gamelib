import Gamelib.Tactic.Brief.Interfaces
import Gamelib.Tactic.Brief.Sieges
import Gamelib.Tactic.Brief.Probe
import Gamelib.Presentation.SpellEffect
import Gamelib.Time.VoiceStealing.Grouped
import Gamelib.Verification.Balance.Cash
import Gamelib.Verification.Balance.Levels
import Gamelib.Verification.Balance.Plans

/-!
# Fen Lanterns | A tower defense on three dikes

The fen sends wisps, runners, shells and a heron along the dikes to the last lamp. The player builds four kinds of towers on fixed pads, upgrades them twice and
helps with two skills. `Siege` plays the rules. All searches and rates come from its players, so they hold for these players and not for people.
-/
namespace GamelibTest.FenLanterns
open Gamelib Lab Gamelib.DesignDoc Siege
open Blockout (Vec)

/-! ## Numbers. Five ticks are one second. Ranges and speeds are centimeters. -/

def foes : List Foe := [
  {name := "Wisp", health := 45, speed := 20, bounty := 6},
  {name := "Skitter", health := 32, speed := 38, bounty := 5, taken := [("blast",20)]},
  {name := "Shellback", health := 130, speed := 14, bounty := 14, cost := 3, taken := [("pierce",10),("light",45)]},
  {name := "Husk", health := 110, speed := 18, bounty := 12, cost := 2, taken := [("pierce",45),("light",10)]},
  {name := "Moth", health := 55, speed := 24, bounty := 9, cost := 2, layer := "air"},
  {name := "Heron", health := 1700, speed := 10, bounty := 150, cost := 10, taken := [("pierce",80),("blast",80),("light",80)], moods := [(50,160)]}]
/-- Two stages in a row, then a choice between two last stages. -/
def tree : List (List Nat) := [[1],[2,3]]
def both : List String := ["ground","air"]
def towers : List Tower := [
  {name := "Needle", next := tree, stages := #[
    {name := "Needle", price := 70, every := 3, range := 450, layers := both, effect := {damage := 10, harm := "pierce"}},
    {name := "Needle II", price := 55, every := 3, range := 480, layers := both, effect := {damage := 23, harm := "pierce"}},
    {name := "Long needle", price := 110, every := 10, range := 750, layers := both, aim := .strong, effect := {damage := 110, harm := "pierce"}},
    {name := "Thorns", price := 110, every := 1, range := 450, layers := both, effect := {damage := 13, harm := "pierce"}}]},
  {name := "Kettle", next := tree, stages := #[
    {name := "Kettle", price := 100, every := 10, range := 480, spread := .ball 150, effect := {damage := 27, harm := "blast"}},
    {name := "Kettle II", price := 75, every := 10, range := 510, spread := .ball 170, effect := {damage := 54, harm := "blast"}},
    {name := "Great pot", price := 130, every := 12, range := 550, spread := .ball 240, effect := {damage := 112, harm := "blast"}},
    {name := "Hot oil", price := 130, every := 6, range := 510, spread := .ball 160, effect := {damage := 58, harm := "blast"}}]},
  {name := "Prism", next := tree, stages := #[
    {name := "Prism", price := 95, every := 8, range := 440, layers := both, effect := {damage := 44, harm := "light"}},
    {name := "Prism II", price := 80, every := 8, range := 460, layers := both, effect := {damage := 82, harm := "light"}},
    {name := "Lens", price := 140, every := 10, range := 480, layers := both, aim := .strong, effect := {damage := 230, harm := "light"}},
    {name := "Split light", price := 140, every := 8, range := 440, layers := both, spread := .chain 5 200 80, effect := {damage := 95, harm := "light"}}]},
  {name := "Chime", next := tree, stages := #[
    {name := "Chime", price := 25, every := 5, range := 680, layers := both, spread := .all, effect := {slow := 60, hold := 7}, aura := some {damage := 125}},
    {name := "Chime II", price := 30, every := 5, range := 720, layers := both, spread := .all, effect := {slow := 70, hold := 7}, aura := some {damage := 140}},
    {name := "Deep bell", price := 60, every := 5, range := 780, layers := both, spread := .all, effect := {slow := 75, hold := 8}, aura := some {damage := 140}},
    {name := "Bright bell", price := 60, every := 5, range := 720, layers := both, spread := .all, effect := {slow := 70, hold := 7}, aura := some {damage := 200}}]}]
def flare : Skill := {name := "Flare", effect := {damage := 120}, spread := .ball 250, wait := 225}
def frost : Skill := {name := "Frost", effect := {slow := 60, hold := 20}, spread := .all, wait := 300}
def game : Siege := {foes, towers, skills := [flare,frost], clear := 25, early := 20, slowest := 75}

/-- A sensible player builds one Chime for six towers that shoot. The list gives the chances of `learner`. -/
def mixed : List Nat := [0,1,2,0,1,2,3]

/-! ## Maps. Lengths are meters. -/

def road (l : List Vec) : Road := .through l
structure Map where
  site : Site
  field : Field
  deriving Repr, Inhabited
def size : Vec := ⟨36,20,0⟩
def dike : Map where
  site := {size, roads := [road [⟨0,4,0⟩,⟨14,4,0⟩,⟨14,14,0⟩,⟨26,14,0⟩,⟨26,6,0⟩,⟨36,6,0⟩]]
           pads := [⟨6,7,0⟩,⟨11,7,0⟩,⟨17,6,0⟩,⟨11,12,0⟩,⟨17,11,0⟩,⟨22,11,0⟩,⟨29,11,0⟩,⟨22,17,0⟩]}
  field := {name := "First Dike", pads := #[], gold := 180, growth := 10, power := 78, offer := [0,1], stars := [1,12,19]
            waves := [[⟨0,0,6,8,0⟩],[⟨0,0,10,6,0⟩],[⟨1,0,10,5,0⟩],[⟨0,0,10,5,0⟩,⟨1,0,12,3,30⟩],[⟨2,0,5,14,0⟩],[⟨2,0,6,12,0⟩,⟨1,0,18,3,20⟩]]}
def sluices : Map where
  site := {size, roads := [road [⟨0,3,0⟩,⟨12,3,0⟩,⟨12,10,0⟩,⟨36,10,0⟩],road [⟨0,17,0⟩,⟨20,17,0⟩,⟨20,10,0⟩,⟨36,10,0⟩]], skies := [road [⟨0,10,0⟩,⟨36,10,0⟩]]
           pads := [⟨5,6,0⟩,⟨9,6,0⟩,⟨15,7,0⟩,⟨16,13,0⟩,⟨9,14,0⟩,⟨23,13,0⟩,⟨23,7,0⟩,⟨28,13,0⟩,⟨28,7,0⟩,⟨15,3.2,0⟩]}
  field := {name := "Twin Sluices", pads := #[], gold := 240, growth := 10, power := 116, offer := mixed, stars := [1,12,19]
            waves := [[⟨0,0,8,6,0⟩],[⟨0,0,6,6,0⟩,⟨0,1,6,6,15⟩],[⟨3,1,5,10,0⟩],[⟨1,0,10,4,0⟩,⟨3,1,5,10,0⟩],[⟨4,2,6,8,0⟩,⟨0,0,8,5,0⟩],[⟨2,0,8,10,0⟩,⟨0,1,10,5,0⟩],
              [⟨4,2,8,6,0⟩,⟨3,1,7,8,0⟩],[⟨2,0,7,10,0⟩,⟨1,1,14,3,10⟩,⟨4,2,6,8,40⟩]]}
def causeway : Map where
  site := {size, roads := [road [⟨0,10,0⟩,⟨8,10,0⟩,⟨8,3,0⟩,⟨28,3,0⟩,⟨28,17,0⟩,⟨16,17,0⟩,⟨16,10,0⟩,⟨36,10,0⟩]], skies := [road [⟨0,16,0⟩,⟨36,10,0⟩]]
           pads := [⟨5,7,0⟩,⟨11,6,0⟩,⟨16,6,0⟩,⟨22,6,0⟩,⟨25,13,0⟩,⟨20,13,0⟩,⟨13,13,0⟩,⟨31,13,0⟩,⟨31,6,0⟩,⟨12,9,0⟩]}
  field := {name := "Heron Causeway", pads := #[], gold := 260, growth := 12, power := 148, offer := mixed, stars := [1,12,19]
            waves := [[⟨0,0,10,5,0⟩],[⟨1,0,12,4,0⟩],[⟨2,0,5,12,0⟩,⟨3,0,3,14,6⟩],[⟨4,1,8,6,0⟩,⟨0,0,10,5,0⟩],[⟨3,0,8,8,0⟩,⟨1,0,10,4,10⟩],[⟨2,0,8,9,0⟩,⟨4,1,8,6,20⟩],
              [⟨2,0,6,10,0⟩,⟨3,0,6,10,5⟩,⟨1,0,14,3,40⟩],[⟨5,0,1,1,0⟩,⟨0,0,14,6,20⟩,⟨4,1,6,10,40⟩,⟨2,0,4,14,60⟩]]}
def maps : List Map := [dike,sluices,causeway]
/-- The map in whole centimeters. Compute it once for each map. -/
def Map.plan (m : Map) : Field := m.site.field m.field
def sites : List Site := maps.map (·.site)
def plans : List Field := maps.map Map.plan
def Map.with (m : Map) (change : Field → Field) : Map := {m with field := change m.field}

/-! ## Win rates of players with sense -/

/-- Both skills: the flare for any enemy near the goal, and the frost for three of them. -/
def hands : List (Option Nat) := [some 1,some 3]
def play (g : Siege) (f : Field) (l : List Order) (skills := hands) (hurry := false) : Run Unit Follow := g.play (lanes f) f {orders := l, skills, hurry}
inductive Who where | learner | careless deriving Repr, DecidableEq
def Who.orders (w : Who) (g : Siege) (f : Field) : Dice → List Order := match w with
  | .learner => let worth := f.worth 450; Siege.learner g f worth
  | .careless => Siege.careless g f
/-- Seeds of the tuning, and two sets that no tuning used. -/
def sets : List Nat := [0,110000,120000]
def sample (g : Siege) (m : Map) (n : Nat := 100) (first : Nat := 0) (skills := hands) (hurry := false) (who := Who.learner) : List Report :=
  let f := m.plan
  let orders := who.orders g f
  g.sample (lanes f) f (fun d => {orders := orders d, skills, hurry}) n first
def share (g : Siege) (m : Map) (n : Nat := 100) (first : Nat := 0) (skills := hands) (hurry := false) (who := Who.learner) : Rat := rate (sample g m n first skills hurry who)
/-- A rate for each set of seeds. The first set belongs to the tuning, so a claim about players must hold in all three. -/
def three (test : Nat → Rat) : List Rat := sets.map test
def mean (l : List Rat) : Rat := l.sum/l.length
/-- All runs of new players on each map, one list for each set. -/
def reports : List (List (List Report)) := maps.map fun m => sets.map (sample game m 200 ·)
def firstRuns : List (List Report) := reports.map List.flatten
def base : List (List Rat) := reports.map (·.map rate)
def rates : List Rat := base.map mean
def goals : List Band := [⟨90/100,1⟩,⟨75/100,90/100⟩,⟨65/100,85/100⟩]
def judged : List Verdict := (firstRuns.zip goals).map fun (l,b) => b.judge (wins l) l.length
def rash : List (List Rat) := maps.map fun m => three (share game m 100 · (who := .careless))
def bare : List (List Rat) := maps.map fun m => three (share game m 100 · (skills := []))
def hasty : List (List Rat) := maps.map fun m => three (share game m 100 · (hurry := true))
/-- In each set of seeds the second row is lower, and the mean is lower by at least `gap`. -/
def below (gap : Rat) (high low : List Rat) : Bool := (high.zip low).all (fun (a,b) => b < a) && mean low+gap ≤ mean high
def Map.offers (m : Map) (l : List Nat) : Map := m.with fun f => {f with offer := l}
def Map.kinds (m : Map) : List Nat := m.field.offer.eraseDups
def Map.without (m : Map) (k : Nat) : Map := m.offers (m.field.offer.filter (· != k))
/-- The rate with one tower alone, and the rates of the later maps without one tower. One row for each tower. -/
def alone : List (List Rat) := maps.map fun m => m.kinds.map fun k => mean (three (share game (m.offers [k]) 24 ·))
def without : List (List Rat) := (maps.drop 1).map fun m => m.kinds.map fun k => mean (three (share game (m.without k) 100 ·))
/-- The easy and the hard mode in percent of the health. -/
def easy : Nat := 75
def hard : Nat := 125
def Map.mode (m : Map) (percent : Nat) : Map := m.with fun f => {f with power := f.power*percent/100}
def easyRates : List (List Rat) := maps.map fun m => three (share game (m.mode easy) 100 ·)
def hardRates : List (List Rat) := maps.map fun m => three (share game (m.mode hard) 100 ·)
/-- The share of new players who take three stars at the first try. -/
def threeStars : List Rat := firstRuns.map fun l => (l.countP (·.stars = 3) : Rat)/l.length

/-! ## Winning plans from a search -/

/-- Each order on each pad: build an allowed tower or upgrade to stage one, two or three. `near` keeps the act and takes another pad, or keeps the pad. An order that is not possible falls away in the game. -/
def plansOf (f : Field) (allowed : List Nat) : PlanSpace Order :=
  let acts := allowed.map .build ++ [1,2,3].map Act.up
  let pads := List.range f.pads.size
  {choices := (pads.flatMap fun p => acts.map (⟨p,·⟩)).toArray, most := 18, near := fun o => pads.map (⟨·,o.act⟩) ++ acts.map (⟨o.pad,·⟩)}
/-- A search for a plan without a leak. It starts at the plan of a sensible player and stops as soon as nothing leaks. -/
def seek (g : Siege) (f : Field) (allowed : List Nat) (rounds seed : Nat) (workers : Nat := 8) : List Order × Rat :=
  let start := Who.learner.orders g {f with offer := allowed} (.ofSeed seed)
  (plansOf f allowed).seek (fun l => ((play g f l).report f).loss f) rounds 8 1 start (.ofSeed seed) workers (enough := some 0)
/-- Plans from three separate searches on each map. -/
def found : List (List (List Order × Rat)) := maps.map fun m => (List.range 3).map fun s => seek game m.plan m.kinds 40 (s+1)
def replay (g : Siege) (m : Map) (p : List Order) (hurry := false) : Run Unit Follow := play g m.plan p (hurry := hurry)
def onMaps {A : Type} (f : Map → List Order → A) : List (List A) := (maps.zip found).map fun (m,l) => l.map fun p => f m p.1
/-- The least loss without one tower, for each tower. -/
def leftOut : List (List Rat) := maps.map fun m => m.kinds.map fun k => (seek game m.plan (m.kinds.erase k) 40 1).2
/-- The least loss with one tower alone. -/
def loneLoss : List (List Rat) := maps.map fun m => m.kinds.map fun k => (seek game m.plan [k] 16 1).2
/-- The same search in a game without armor. It must find a Needle plan without a leak, or its silence about the real game means little. -/
def soft : Siege := {game with foes := game.foes.map fun f => {f with taken := []}}
def spots (seed : Nat) (rounds : Nat := 16) : Bool := (seek soft dike.plan [0] rounds seed 1).2 = 0
/-- One of the found plans loses nothing if the boss has this percent of its health. -/
def holds (percent : Nat) : Bool :=
  let g := {game with foes := game.foes.map fun f => if f.cost = 10 then {f with health := f.health*percent/100} else f}
  (found.getD 2 []).any fun p => (replay g causeway p.1).world.lives = 20
/-- The same plan in a hurry: lives, and the time as a share of the calm run. -/
def rushed : List (List (Nat × Rat)) := onMaps fun m p => let fast := (replay game m p true).world; (fast.lives,(fast.time : Rat)/(replay game m p).world.time)

/-! ## Single numbers of towers -/

/-- Power for a hundred coins of the first stage against two equal enemies. The Chime sells time, so it is no fighter. -/
def worthFoe (t : Tower) (f : Foe) : Rat := 100*(t.stage 0).power f 2/(t.stage 0).price
def fighters : List Tower := towers.take 3
def plain : Foe := {name := "test", health := 1, speed := 1, bounty := 0}
/-- Added power against three plain enemies for each hundred coins, on the way to each last stage. -/
def gains (t : Tower) : List Rat := [2,3].flatMap fun last => (stepWorth ([1,last].map fun k => ((t.stage k).price/100,(t.stage k).power plain 3)) ((t.stage 0).power plain 3))
/-- Situations for the choice of a last stage: one great enemy, a crowd, a road that is far away, and other towers in range. -/
inductive Case where | giant | crowd | far | friends deriving Repr, DecidableEq
def cases_ : List Case := [.giant,.crowd,.far,.friends]
def lastWorth (t : Tower) (k : Nat) : Case → Rat
  | .giant => (t.stage k).power plain+(t.stage k).effect.slow
  | .crowd => (t.stage k).power plain 8
  | .far => (t.stage k).range
  | .friends => ((t.stage k).aura.getD {}).damage

/-! ## Waves -/

/-- The enemies of all waves, from the first map to the last one. -/
def meetings (l : List Map := maps) : List (List Nat) := l.flatMap fun m => m.field.waves.map (·.map (·.foe))
def rises (m : Map) : List Rat := let l := threat game m.field; (l.zip (l.drop 1)).map fun (a,b) => b/a
/-- New enemies of a map without a tower that gives power for its price against them. Each map has its own offer, so each map gets its own check. -/
def unmet (m : Map) : List (Nat × Nat) := unanswered (meetings [m]) [m.kinds] fun f k => 200 ≤ worthFoe (game.tower k) (foes.getD f default)
/-- Places that see six meters or more of a way through the air. -/
def airPads (m : Map) : List Nat := (List.range m.site.skies.length).map fun k => (m.site.cover 4.5 m.site.skies).countP fun l => 6 ≤ l.getD k 0

/-! ## Money -/

/-- One pad of the game as a small system: build, upgrade and sell. The search looks for a circle with a gain. -/
def trade (refund : Nat) (t : Tower) : System (Option (Nat × Nat)) Act Int where
  initial := none
  step s a := match a,s with
    | .build _,none => let p := (t.stage 0).price; some ⟨some (0,p),[-(p : Int)]⟩
    | .up n,some (level,spent) => if (t.next.getD level []).contains n then let p := (t.stage n).price; some ⟨some (n,spent+p),[-(p : Int)]⟩ else none
    | .sell,some (_,spent) => some ⟨none,[(spent*refund/100 : Nat)]⟩
    | _,_ => none
def cheat (refund : Nat) : Bool := towers.any fun t => ((trade refund t).profitable [.build 0,.up 1,.up 2,.up 3,.sell] 4 1000).isSome
/-- Numbers that a designer may change. -/
def knobs : List (Knob Siege) :=
  let skill (g : Siege) (k : Nat) (e : Effect → Effect) : Siege := {g with skills := g.skills.modify k fun s => {s with effect := e s.effect}}
  [⟨"refund",(·.refund),fun g v => {g with refund := v.toNat},0,100⟩,⟨"clear",(·.clear),fun g v => {g with clear := v.toNat},10,60⟩,
  ⟨"rest",(·.rest),fun g v => {g with rest := v.toNat},25,100⟩,⟨"early",(·.early),fun g v => {g with early := v.toNat},0,40⟩,
  ⟨"slowest",(·.slowest),fun g v => {g with slowest := v.toNat},50,80⟩,
  ⟨"flare",fun g => (g.skills.headD default).effect.damage,fun g v => skill g 0 ({· with damage := v.toNat}),40,200⟩,
  ⟨"frost",fun g => (g.skills.getD 1 default).effect.slow,fun g v => skill g 1 ({· with slow := v.toNat}),20,80⟩]
def limitsOk (g : Siege) : Bool := !cheat g.refund && g.slowest ≤ 80 && g.towers.all fun t => t.stages.all fun s => 0 < s.every && 0 < s.price

/-! ## Career: stars open the next map and buy small permanent gifts -/

def shop : Career.Shop := ⟨[⟨"Coin purse",[2,3,4],[]⟩,⟨"Long fuse",[3,4],[]⟩,⟨"Good scrap",[2,3],[(0,1)]⟩]⟩
def gifted (levels : List Nat) : Siege := {game with refund := game.refund+5*levels.getD 2 0, skills := [{flare with effect := {damage := 120*(10+levels.getD 1 0)/10}},frost]}
def purse (levels : List Nat) (m : Map) : Map := m.with fun f => {f with gold := f.gold+10*levels.getD 0 0}
/-- A player plays the first map that is still open. The coins are the new stars of the run, and one for the try. -/
def campaign (runs seed : Nat) : List (Career.Entry (Nat × Nat)) :=
  Career.play (R := Nat × Nat) shop shop.cheapest (run := fun levels (past : List (Nat × Nat)) dice =>
    let k := min 2 ((List.range 3).countP fun m => past.any fun (p : Nat × Nat) => p.1 = m && 0 < p.2)
    let g := gifted levels
    let f := (purse levels (maps.getD k default)).plan
    let s := ((play g f (Who.learner.orders g f dice)).report f).stars
    let old := (past.filter (·.1 = k)).foldl (fun m p => max m p.2) 0
    ((k,s),1 + (s - old))) runs (.ofSeed seed)
/-- Forty players from each set of seeds. -/
def campaigns : List (List (Career.Entry (Nat × Nat))) := sets.flatMap fun s => sweep 40 fun k => campaign 9 (s+k)
def finished (c : List (Career.Entry (Nat × Nat))) : Bool := c.any fun e => e.result.1 = 2 && 0 < e.result.2
/-- All gifts on the last map. -/
def rich : List Rat := three (share (gifted [3,2,2]) (purse [3,2,2] causeway) 100 ·)

/-! ## Interface. The picture is 1080 units high. One meter of the map is 48 units. -/

open Menu in
def style : Menu.Style where
  colors := [⟨"marsh",⟨24,44,48⟩,"the ground"⟩,⟨"ink",⟨12,16,24⟩,"a plate that carries text"⟩,⟨"paper",⟨244,240,226⟩,"text"⟩,⟨"gold",⟨255,204,92⟩,"money"⟩,
    ⟨"pierce",⟨110,185,250⟩,"piercing damage"⟩,⟨"blast",⟨196,80,30⟩,"blasts"⟩,⟨"light",⟨250,250,170⟩,"light"⟩,⟨"loss",⟨230,60,90⟩,"a leak"⟩]
  faces := [⟨"head",{size := 40},"numbers that matter now"⟩,⟨"note",{size := 32, narrow := 14/25},"the next wave"⟩,⟨"tag",{size := 26, narrow := 14/25},"a name with its price"⟩]
def look : Menu.Look := style.look
def phone : Menu.Device := {name := "phone of 6.5 inches", height := 6.8, distance := 32, arc := 12}
/-- Side of a touch target, in units. On the phone 112 units are seven millimeters. -/
def target : Rat := 112
/-- The height of the smallest enemy on the picture: 0.8 meters of the map. A first draft with 0.6 meters gave 20 minutes of arc on the phone. -/
def drawn : Rat := 48*8/10
def millimeters (d : Menu.Device) (units : Rat) : Float := Menu.real units*d.height*10/Menu.real d.units
def plate (name : String) (x y w h : Rat) (order : Nat) (text : List String) (face : String) (opens : Option String := none) (ink : String := "paper") : Menu.Element where
  name
  shape := .box x y w h
  fill := .flat "ink"
  order
  opens
  labels := text.zipIdx.map fun (s,i) => {text := s, face, ink, at_ := ⟨x+8,y+8+(i : Nat)*42⟩, width := w-16}
def rat (x : Float) : Rat := ((x*10).round.toInt64.toInt : Rat)/10
def screenOf (p : Vec) : Menu.P := ⟨96+48*rat p.x,60+48*rat p.y⟩
def hud : List Menu.Element := [plate "money" 100 58 260 60 1 ["Gold 1240"] "head" (ink := "gold"),plate "lives" 380 58 240 60 2 ["Lives 20"] "head",
  plate "preview" 640 58 640 60 3 ["Next: 18 Skitter, 6 Shellback"] "note",plate "pause" 1690 58 target target 4 ["II"] "head" (some "pause"),
  plate "flare" 1690 790 target target 5 ["Flare"] "tag" (some "flare"),plate "frost" 1690 910 target target 6 ["Frost"] "tag" (some "frost")]
/-- One button for each kind of tower around a pad with a width of 1.8 meters. -/
def ring (m : Map) : Menu.Ring := {count := m.kinds.length, side := target, hole := 87}
/-- The picture with the ring open. `moves` lets the ring leave the border and the plates. -/
def building (m : Map) (p : Vec) (moves : Bool := true) : Option (Menu.P × Menu.Screen) :=
  ((ring m).place (screenOf p) (if moves then (96,54,1824,1026) else (-999,-999,9999,9999)) (if moves then hud.map (·.shape) else [])).map fun (shift,l) => (shift,{
    name := "ring", width := 1920, back := .flat "marsh"
    elements := hud ++ (m.kinds.zip l).zipIdx.map fun ((k,c),i) => let t := game.tower k; plate t.name c.x c.y target target (10+i) [t.name,toString (t.stage 0).price] "tag" (some t.name)})
def limits : Menu.Screen.Limits := {target}
/-- Each pad whose ring has a fault, does not fit or moves farther than two meters. -/
def rings (moves : Bool := true) : List (String × Vec) := maps.flatMap fun m => (m.site.pads.filter fun p => match building m p moves with
  | some (shift,s) => 96*96 < shift.sq || s.faults look limits != []
  | none => true).map (m.field.name,·)
/-- Pages for a pad controller. The cursor jumps from pad to pad. -/
def nav (asks : Bool := true) : Menu.Nav where
  roots := ["field"]
  pages := [
    {name := "field", columns := 4, closes := false, entries := (List.range 8).map fun i => ⟨s!"pad {i}",.go (if i%2 = 0 then "empty pad" else "tower"),false,none⟩
     keys := [(.key "x",⟨"flare",.act "flare",false,none⟩),(.key "y",⟨"frost",.act "frost",false,none⟩),(.key "menu",⟨"pause",.go "pause",false,none⟩)]},
    {name := "empty pad", entries := towers.map fun t => ⟨t.name,.act s!"build {t.name}" 1,false,none⟩},
    {name := "tower", entries := [⟨"upgrade",.act "upgrade" 1,false,none⟩,⟨"sell",if asks then .go "sure" else .act "sell" 1,!asks,none⟩]},
    {name := "sure", asks := true, remembers := false, entries := [⟨"keep",.act "keep" 1,false,none⟩,⟨"sell",.act "sell" 2,true,none⟩]},
    {name := "pause", entries := [⟨"continue",.act "continue" 1,false,none⟩,⟨"slow mode",.act "slow mode",false,none⟩]}]
/-- Seconds to an entry with a pad controller. -/
def reachFor (goal : String) : Option Float := ((nav).quickest ((nav).start "field") [goal] (cmds := [.up,.down,.left,.right,.ok,.back,.key "x",.key "y"])).map fun l => ({} : Menu.Player).seconds ((nav).answers ((nav).start "field") l) true

/-! ## Effects and sound -/

/-- The flare hits one tick after the touch. The ring shows its true radius for that time. -/
def flareEffect (radius : Float := 2.5) : SpellEffect.Skill where
  name := "Flare"
  rank := 3
  strikes := [⟨0.2,0.3,.disc 0 0 2.5⟩]
  layers := [{name := "ring", area := .disc 0 0 radius, color := ⟨255,170,70⟩, start := 0, full := 0.02, fade := 0.3, stop := 0.6},
    {name := "burst", role := .detail, area := .disc 0 0 1.5, color := ⟨250,190,120⟩, opacity := 0.6, start := 0.2, full := 0.25, fade := 0.35, stop := 0.7}]
def eyes : SpellEffect.Demands := {react := 0.1, grounds := [⟨24,44,48⟩,⟨70,62,48⟩]}
/-- Seconds that the picture of a shot flies at this speed, in meters for each second, over the longest range. The rules apply the damage at the shot. -/
def flight (speed : Nat) : Rat := ((towers.flatMap fun t => t.stages.toList).foldl (fun m s => max m s.range) 0 : Rat)/(100*speed)
/-- The picture and the sound of each event that a player must notice. -/
def cue : Event → Option (String × String)
  | .began _ => some ("banner with the wave","horn")
  | .entered _ => some ("fog opens","splash")
  | .shot _ k _ _ _ => some ("shot and spark",(game.tower k).name)
  | .cast k _ _ => some ((game.skills.getD k default).name,"whoosh")
  | .slain .. => some ("puff and coin","coin")
  | .leaked .. => some ("red border and a falling heart","broken lamp")
  | .cleared .. => some ("purse fills","purse")
  | .won => some ("all lamps burn","bells")
  | .lost => some ("the last lamp goes out","low bell")
  | .struck .. | .fell _ => none
def loudSeeds : List Nat := ((sets.zip (reports.getD 2 [])).flatMap fun (s,l) => l.zipIdx.map fun (r,k) => (s+k,r)).filterMap fun (k,r) => if 4 ≤ r.lost.sum then some k else none
/-- Runs of the last map that lose at least four lives. -/
def loudRuns : List (Run Unit Follow) := let f := causeway.plan; let o := Who.learner.orders game f; let a := loudSeeds.toArray; sweep a.size fun i => play game f (o (.ofSeed (a.getD i 0)))
/-- All clips of a run: a tower takes its own number for three ticks, and a leak takes nine for five ticks. A leak during the sound of another leak needs no new sound.
A draft gave each leak a sound, and four leaks in one second took all voices. -/
def clips (x : Run Unit Follow) : List (Booking Unit Nat) :=
  let l := (x.log.toList.foldl (init := ([],0)) fun (out,free) e => match e.event with
    | .shot _ k _ _ _ => ((e.atTime,k,3) :: out,free)
    | .leaked .. => if free ≤ e.atTime then ((e.atTime,9,5) :: out,e.atTime+5) else (out,free)
    | _ => (out,free)).1.reverse
  l.filterMap fun (t,k,n) => (Window.ofBounds? t (t+n)).map fun w => ⟨(),k,w⟩
/-- The phone plays `voices` voices, and at most three of them belong to one kind of tower. -/
def mixer (rank : Nat → Nat) (voices : Nat := 3) : VoicePool.Grouped Nat Nat where
  pool := {limit := voices, score := fun v w => if rank w.task < rank v.task then some (rank w.task) else none}
  group := id
  limit := fun _ => 3
/-- Leak sounds that do not play in full. -/
def masked (rank : Nat → Nat) (voices : Nat) (x : Run Unit Follow) : Nat := (((mixer rank voices).durations () (clips x)).filter fun (v,n) => v.task = 9 && n < 5).length
def loud (k : Nat) : Nat := if k = 9 then 2 else 1

/-! ## Session and first map -/

/-- Minutes of the wins, in tenths: the middle and nine of ten. -/
def minutes (l : List Report) : Option Nat × Option Nat := let s := (l.filter (·.won)).map fun r => r.ticks/30; (quantile 50 s,quantile 90 s)
def firstPlan : List Order := [⟨1,.build 0⟩,⟨4,.build 1⟩,⟨1,.up 1⟩,⟨4,.up 1⟩,⟨5,.build 0⟩,⟨2,.build 1⟩,⟨5,.up 1⟩]
def firstRun : Report := (play game dike.plan firstPlan).report dike.plan
def flow : Flow := {quiet := 90, push := 160, slack := 6, beats := [
  {name := "Empty village", seconds := 15, role := .story, story := "The fen has put out every lamp but one. The bell keeper asks for help.", art := ["bell","fog","one lamp"]},
  {name := "First needle", seconds := 32, role := .teach, skill := "build beside a bend", strain := 1, reward := "gold", art := ["pad glow","needle","wisp"]},
  {name := "More wisps", seconds := 29, role := .test, skill := "build beside a bend", strain := 2, reward := "gold", art := ["wisp","coin sound"]},
  {name := "Fog lifts", seconds := 10, role := .rest, strain := 0, story := "Two more lamps burn on the far dike.", art := ["fog","far lamps"]},
  {name := "Runners", seconds := 25, role := .teach, skill := "use a flare", strain := 3, reward := "the flare", art := ["skitter","flare ring"]},
  {name := "Mixed crowd", seconds := 34, role := .test, skill := "use a flare", strain := 4, reward := "gold", art := ["skitter","wisp"]},
  {name := "Quiet dike", seconds := 10, role := .rest, strain := 0, story := "A shell scrapes over the stones.", art := ["frogs","scraping"]},
  {name := "First shell", seconds := 48, role := .teach, skill := "kettles break shells", strain := 4, reward := "gold", art := ["shellback","kettle","sparks on the shell"]},
  {name := "Shells and runners", seconds := 54, role := .test, skill := "kettles break shells", strain := 6, reward := "three stars", art := ["shellback","skitter","bell chime"]}]}
/-- The time of each wave of the guided plan with the ten seconds before it. -/
def measures : List Flow.Measure := (["First needle","More wisps","Runners","Mixed crowd","First shell","Shells and runners"].zip firstRun.times).map fun (b,t) => {beat := b, usual := some (t.toFloat/5+10)}
def marks : List Mark := [⟨"First Dike",95/100,3/100⟩,⟨"Twin Sluices",85/100,5/100⟩,⟨"Heron Causeway",73/100,6/100⟩]
def now : List (String × Rat) := (maps.map (·.field.name)).zip rates

/-! ## Brief -/

/-- Runs for the cheap copies of slow checks with a fault. -/
def few : Nat := 16
/-- A map on which every player wins. -/
def tame : Map := dike.mode 20
/-- One picture of the slow mode or of double speed plays this many ticks. -/
def frames (l : List Nat) : Run Unit Follow := let f := causeway.plan
  l.foldl (fun x n => game.run (lanes f) f (follow game) n x) (game.begin_ (lanes f) f {orders := Who.learner.orders game f (.ofSeed 5), skills := hands})
def drops (l : List Rat) (low high : Rat) : Bool := (l.zip (l.drop 1)).all fun (a,b) => low ≤ a-b && a-b ≤ high
/-- The tower whose absence costs most. -/
def neediest (l : List Rat) : Nat := l.zipIdx.foldl (fun b x => if x.1 < b.1 then x else b) (2,0) |>.2

def brief : List (Brief Nat) := [
  ⟨1,"Maps on solids",[``sites],[
    .sample "Each road, each pad and all solids fit together with free ground between them" (maps.all fun m => m.site.issues == []),
    .sample "A wisp needs between 35 and 90 seconds from the entrance to the goal" (maps.all fun m => (m.site.walks (foes.getD 0 default) 5).all fun t => 35 ≤ t && t ≤ 90)]⟩,
  ⟨2,"Build places and range",[``Map,``airPads],[
    .sample "Each pad sees between 4 and 26 percent of the roads at a range of 4.5 meters" (maps.all fun m => (m.site.shares 4.5).all fun s => 0.04 ≤ s && s ≤ 0.26),
    .sample "On each map with moths, four pads or more see six meters of their way" ((maps.drop 1).all fun m => (airPads m).all (4 ≤ ·)),
    .review "Watch where new players build first and whether they look at the range circle."]⟩,
  ⟨3,"Towers and enemies",[``foes,``towers,``worthFoe],[
    .sample "No fighting tower is among the best against every enemy, and none is weak against every enemy" (staples fighters foes worthFoe == [] && idle fighters foes worthFoe 40 == []),
    .sample "Each enemy with an armor meets a tower that does twice as much for its price as another one" ((foes.filter fun f => f.taken.any (·.2 < 50)).all fun f => let l := fighters.map (worthFoe · f); 2*(l.foldl min 100000) ≤ l.foldl max 0),
    .sample "No price is zero and no sale earns money, also at the ends of all ranges" (stress knobs game limitsOk == [])]⟩,
  ⟨4,"Upgrades",[``gains,``lastWorth],[
    .sample "A hundred coins of an upgrade add between 150 and 700 power for each fighting tower" (fighters.all fun t => (gains t).all fun x => 150 ≤ x && x ≤ 700),
    .sample "Each last stage is the better one in some case" (towers.all fun t => deadEnds t.next cases_ (lastWorth t) == []),
    .review "Ask players why they chose a last stage."]⟩,
  ⟨5,"Win rate of a new player",[``reports,``goals,``flare],[
    .sample "A new player with sense wins inside the target of each map" (judged.all (· == .inside)),
    .sample "Each map is harder than the map before by 5 to 20 points" (drops rates (5/100) (20/100)),
    .sample "Skills add at least 10 points on each map" ((base.zip bare).all fun (a,b) => below (10/100) a b),
    .sample "The time limit stops none of these games" (firstRuns.all (unfinished · = 0)),
    .sample "Skills without a tower lose each map" (maps.all fun m => !(play game m.plan []).world.over.any id)]⟩,
  ⟨6,"Careless player",[``rash],[
    .sample "On the later maps upgrades and good places win at least 15 points more often than a tower at any place" (((base.zip rash).drop 1).all fun (a,b) => below (15/100) a b)]⟩,
  ⟨7,"One tower is not enough",[``alone,``loneLoss],[
    .sample "A new player with one kind of tower wins at least 10 points less often" ((alone.zip rates).all fun (l,r) => l.all (· + 1/10 ≤ r)),
    .sample "The search finds no plan of one tower without a leak on any map" (loneLoss.all fun l => l.all (0 < ·)),
    .sample "The same search finds a plan of Needles in a game without armor" (let (found,runs) := powerOf spots 10 9000; 9*runs ≤ 10*found)]⟩,
  ⟨8,"Every tower has a use",[``without,``leftOut],[
    .sample "Without any tower a new player loses four points or more on a later map, and no tower costs more than ten points"
      (idle [0,1,2,3] [0,1] (fun a m => rates.getD (m+1) 0 - (without.getD m []).getD a 0) (4/100) == [] && (without.zip (rates.drop 1)).all fun (l,r) => l.all (· ≤ r + 1/10)),
    .sample "The second map needs the Kettle most, and the third map needs another tower most" (neediest (without.getD 0 []) = 1 && neediest (without.getD 1 []) ≠ 1),
    .sample "Searches find plans without a leak on each map, and on the later maps also without any tower that the player leaves out" (found.all (fun l => l.all (·.2 = 0)) && (leftOut.drop 1).all fun l => l.all (· = 0))]⟩,
  ⟨9,"Waves",[``plans,``rises,``meetings,``unmet],[
    .sample "No wave has more than three times the health of the wave before" (maps.all fun m => leaps (threat game m.field) 3 == []),
    .sample "At least one wave of each map is a rest after a harder one" (maps.all fun m => (rises m).any (· < 1)),
    .sample "Each wave shows at most one new enemy" (crowdedDebuts (meetings) == []),
    .sample "Each map offers a tower with 200 power for a hundred coins against each of its enemies" (maps.all fun m => unmet m == [])]⟩,
  ⟨10,"Money and early calls",[``trade,``rushed],[
    .sample "A sale at the full price is still no gain, and one percent more would be" (!cheat 100 && cheat 101),
    .sample "Calling waves early saves half of the time and keeps some good plan alive on each map" (rushed.all fun l => l.any fun (n,t) => 10 ≤ n && t ≤ 1/2),
    .sample "Calling waves early costs a new player at least 10 points on the later maps" (((base.zip hasty).drop 1).all fun (a,b) => below (10/100) a b),
    .sample "Of the players who lose lives in the first four waves, half or more still win" (firstRuns.all fun l => 20 ≤ (comeback l 4).2 && 1/2 ≤ (comeback l 4).1)]⟩,
  ⟨11,"Boss",[``holds],[
    .sample "A plan without a leak still holds a boss with 50 percent more health, and none holds one with 150 percent more" ([100,150].all holds && !holds 250),
    .review "Ask whether players saw that the heron walks faster below half of its health."]⟩,
  ⟨12,"Difficulty",[``easyRates,``hardRates],[
    .sample "The easy mode adds at least 2 points on each map, and the hard mode takes at least 5" ((easyRates.zip base).all (fun (a,b) => mean b+2/100 ≤ mean a) && (base.zip hardRates).all fun (a,b) => below (5/100) a b),
    .sample "Hard still wins at least a third of the runs" (hardRates.all fun l => l.all (1/3 ≤ ·))]⟩,
  ⟨13,"Pause and speed",[``frames],[
    .sample "Double speed, slow mode and pauses give the same game" (let x := frames (List.replicate 1000 2); let y := frames ((List.replicate 500 [0,1,0,1,2]).flatten); x.log == y.log && x.world.gold == y.world.gold && 100 < x.log.size)]⟩,
  ⟨14,"Parameters and saved results",[``knobs,``marks],[
    .sample "Each number lies in its range" (outside knobs game == []),
    .sample "No rate moved since the last review" (moved marks now == [])]⟩,
  ⟨15,"Campaign",[``shop,``campaigns,``threeStars],[
    .sample "Of 120 players 95 percent finish the last map in nine runs" (95*campaigns.length ≤ 100*campaigns.countP finished),
    .sample "Nobody plays more than three runs without a purchase, and each gift can be bought" (shop.stuck == [] && campaigns.all fun c => Career.drought shop c ≤ 3),
    .sample "Between a fifth and three quarters of new players take three stars at the first try, and each map gives them less often" (threeStars.all (fun x => 1/5 ≤ x && x ≤ 3/4) && drops threeStars (1/100) 1),
    .sample "All gifts together leave the last map a risk" (rich.all (· ≤ 90/100))]⟩,
  ⟨16,"Interface",[``ring,``nav,``phone],[
    .sample "The ring around each pad fits the picture, covers nothing, moves less than two meters and has touch targets of seven millimeters" (rings.isEmpty && 7 ≤ millimeters phone target),
    .sample "The whole map with its entrances and its goal fits the picture" (maps.all fun m => let p := screenOf m.site.size; p.x ≤ 1824 && p.y ≤ 1026),
    .sample "Without the shift some rings cover a plate or leave the safe area" (!(rings false).isEmpty),
    .sample "Letters keep 12 minutes of arc on the phone, and an enemy keeps 25" (phone.small style == [] && 25 ≤ Menu.Device.arcOf phone drawn),
    .sample "No page is a trap and no sale happens by a double press" (nav.faults == [] && (nav false).faults != []),
    .sample "A pad controller builds in four seconds and casts a flare in two" ((reachFor "build Kettle").any (· ≤ 4) && (reachFor "flare").any (· ≤ 2)),
    .review "Let players with a phone, a mouse and a controller build ten towers. Count wrong taps."]⟩,
  ⟨17,"Reading without color",[``style],[
    .sample "The three damage colors differ also for players who see no color" (style.confused [("pierce","blast"),("blast","light"),("pierce","light")] 20 == []),
    .review "Show each enemy as a gray shape of 30 units. Ask players for its name and for its counter."]⟩,
  ⟨18,"Effects and sound",[``flareEffect,``cue,``mixer],[
    .sample "The ring of the flare shows the true area in time" ((flareEffect).issues eyes == [] && (flareEffect 4).issues eyes != []),
    .sample "No shot flies longer than one tick, so the picture and the damage agree" (flight 40 ≤ 1/5),
    .sample "Each event of the loud runs has a picture and a sound" (loudRuns.all fun x => x.log.all fun e => (cue e.event).isSome),
    .sample "With three voices each leak sound plays in full in all loud runs" (loudRuns.length ≥ 100 && (loudRuns.map (masked loud 3)).sum = 0),
    .sample "Without a priority some leak sounds get lost" (0 < (loudRuns.map (masked (fun _ => 1) 3)).sum),
    .review "Play the last wave of the third map with closed eyes. Can you hear a leak?"]⟩,
  ⟨19,"Length of a map",[``reports,``minutes],[
    .sample "Half of the wins take between 3 minutes and 5, 9 and 15 minutes" (((firstRuns.map fun l => (minutes l).1.getD 999).zip [50,90,150]).all fun (a,b) => 30 ≤ a && a ≤ b)]⟩,
  ⟨20,"Flow of play",[``flow],[
    .sample "The guided plan of the first map loses no life" (firstRun.won && firstRun.lives = 20),
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .review "Play the first map with new players. Note the time of the first tower and the first question."]⟩]

/-! ## Aims. No person has played this game yet, so no aim is confirmed. -/

def version : String := Brief.version (game,maps)
def fit : Brief.Basis := .fitted "The limit repeats a result of the simulation."
def wish : Brief.Basis := .assumed "A choice of the designer. No play test supports it yet."
def aims : List (Brief.Aim Nat) :=
  let row (k : Nat) (player : String) (fits wishes : List String) (gaps : List String := []) : Brief.Aim Nat := ⟨k,player,fits.map (.limit · fit) ++ wishes.map (.limit · wish),gaps⟩
  [row 1 "Sees the whole way of the enemies at once." ["A wisp needs between 35 and 90 seconds from the entrance to the goal"] [],
  row 2 "Compares places before the first tower." ["Each pad sees between 4 and 26 percent of the roads at a range of 4.5 meters"] ["On each map with moths, four pads or more see six meters of their way"],
  row 3 "Changes the defense after a look at the next wave." [] ["Each enemy with an armor meets a tower that does twice as much for its price as another one"],
  row 4 "Weighs an upgrade against a second tower." ["A hundred coins of an upgrade add between 150 and 700 power for each fighting tower"] [],
  row 5 "Loses because of a choice and knows which one." ["Each map is harder than the map before by 5 to 20 points"] ["A new player with sense wins inside the target of each map"] ["The rule for a new player is a guess. No record of real players supports it."],
  row 6 "Learns that a good place matters." ["On the later maps upgrades and good places win at least 15 points more often than a tower at any place"] [],
  row 7 "Mixes towers." [] ["The search finds no plan of one tower without a leak on any map"] ["The search can miss a plan. Its silence is no proof."],
  row 8 "Finds an own favorite." ["Without any tower a new player loses four points or more on a later map, and no tower costs more than ten points"] [],
  row 9 "Gets a rest after a hard wave." [] ["No wave has more than three times the health of the wave before"],
  row 10 "Chooses between safety and speed." ["Calling waves early costs a new player at least 10 points on the later maps"] [],
  row 11 "Holds the breath when the heron comes near." ["A plan without a leak still holds a boss with 50 percent more health, and none holds one with 150 percent more"] [],
  row 12 "Finds a level that fits." ["Hard still wins at least a third of the runs"] [],
  row 13 "Takes the time that a choice needs." [] ["Double speed, slow mode and pauses give the same game"] ["The proof holds for equal commands in equal ticks. A person gives other commands in slow mode."],
  row 14 "Finds the game as it was after a repair." ["No rate moved since the last review"] [],
  row 15 "Comes back for the next star." ["Between a fifth and three quarters of new players take three stars at the first try, and each map gives them less often"] ["Of 120 players 95 percent finish the last map in nine runs"],
  row 16 "Builds without looking at the buttons." [] ["Letters keep 12 minutes of arc on the phone, and an enemy keeps 25"] ["No check covers a mouse."],
  row 17 "Tells enemies apart at a glance." [] ["The three damage colors differ also for players who see no color"],
  row 18 "Hears a leak without a look." ["Without a priority some leak sounds get lost"] ["With three voices each leak sound plays in full in all loud runs"],
  row 19 "Finishes a map in a break." ["Half of the wins take between 3 minutes and 5, 9 and 15 minutes"] [],
  ⟨20,"Learns one idea at a time and rests between them.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 20) rows
  guardBriefSamples rows ``brief (tries := 60) (tools := [``few,``sets,``marks,``sample,``cue,``rat,``plain])
    (broken := [("A new player with sense wins inside the target of each map",(goals.getD 0 default).judge (wins (sample game (dike.mode 300) few)) few == .inside),
      ("Each map is harder than the map before by 5 to 20 points",drops [share game tame few,share game (dike.mode 19) few] (5/100) (20/100)),
      ("Skills add at least 10 points on each map",below (10/100) (three (share game tame few ·)) (three (share game tame few · (skills := [])))),
      ("The time limit stops none of these games",unfinished (sample {game with rest := 30000} dike few) = 0),
      ("Skills without a tower lose each map",!(play game (dike.mode 1).plan []).world.over.any id),
      ("On the later maps upgrades and good places win at least 15 points more often than a tower at any place",below (15/100) (three (share game tame few ·)) (three (share game tame few · (who := .careless)))),
      ("A new player with one kind of tower wins at least 10 points less often",share soft (tame.offers [0]) few + 1/10 ≤ share soft tame few),
      ("The search finds no plan of one tower without a leak on any map",!spots 64),
      ("The same search finds a plan of Needles in a game without armor",(powerOf (fun s => (seek game dike.plan [0] 2 s 1).2 = 0) 10 9000).1 ≥ 9),
      ("Without any tower a new player loses four points or more on a later map, and no tower costs more than ten points",share soft tame few - share soft (tame.without 1) few ≥ 4/100),
      ("The second map needs the Kettle most, and the third map needs another tower most",neediest ([0,1,2,3].map fun k => share soft ((sluices.mode 90).without k) few) = 1),
      ("Searches find plans without a leak on each map, and on the later maps also without any tower that the player leaves out",(seek game dike.plan [1] 4 1).2 = 0),
      -- The last map at the first place shows two new enemies in its third wave.
      ("Each wave shows at most one new enemy",crowdedDebuts (meetings [causeway]) == []),
      ("Each map offers a tower with 200 power for a hundred coins against each of its enemies",unmet (sluices.offers [1,3]) == []),
      ("Calling waves early saves half of the time and keeps some good plan alive on each map",(play game causeway.plan firstPlan (hurry := true)).world.lives ≥ 10),
      ("Calling waves early costs a new player at least 10 points on the later maps",below (10/100) (three (share game tame few ·)) (three (share game tame few · (hurry := true)))),
      ("Of the players who lose lives in the first four waves, half or more still win",1/2 ≤ (comeback (sample game (dike.mode 300) few) 4).1),
      ("A plan without a leak still holds a boss with 50 percent more health, and none holds one with 150 percent more",holds 400),
      ("The easy mode adds at least 2 points on each map, and the hard mode takes at least 5",mean (three (share game tame few ·)) + 2/100 ≤ mean (three (share game (tame.mode easy) few ·))),
      ("Hard still wins at least a third of the runs",1/3 ≤ share game (causeway.mode 300) few),
      -- A clock that counts pictures in place of ticks ends in another state.
      ("Double speed, slow mode and pauses give the same game",(frames (List.replicate 1000 2)).log == (frames (List.replicate 1000 1)).log),
      ("No rate moved since the last review",moved marks (now.map fun (n,x) => (n,x/2)) == []),
      ("Of 120 players 95 percent finish the last map in nine runs",finished (campaign 1 1)),
      ("Nobody plays more than three runs without a purchase, and each gift can be bought",({shop with items := shop.items.map fun i => {i with needs := [(9,1)]}} : Career.Shop).stuck == []),
      ("Between a fifth and three quarters of new players take three stars at the first try, and each map gives them less often",(sample game tame few).countP (·.stars = 3) < few),
      ("All gifts together leave the last map a risk",share game (causeway.mode 20) few ≤ 90/100),
      ("Each event of the loud runs has a picture and a sound",(cue (.fell 0)).isSome),
      ("With three voices each leak sound plays in full in all loud runs",(loudRuns.map (masked (fun _ => 1) 3)).sum = 0),
      ("Without a priority some leak sounds get lost",0 < (loudRuns.map (masked loud 3)).sum),
      ("Half of the wins take between 3 minutes and 5, 9 and 15 minutes",(minutes (sample {game with rest := 1000} dike few)).1.getD 999 ≤ 50)])
  guardBriefMap rows (Brief.MapTopic.sieges ++ Brief.MapTopic.campaigns ++ Brief.MapTopic.direction) [("Enemies and towers",[3]),("Ways and places",[1]),("Range over the ways",[2]),("Upgrades",[4]),
    ("Waves",[9]),("New enemies and their answers",[9]),("Money",[10]),("Win rate of a new player",[5]),("Careless player",[6]),("One tower alone",[7]),("Different winning plans",[8]),
    ("Skills and early calls",[5,10]),("Difficulty steps",[5,12]),("Pause and double speed",[13]),("Building on the screen",[16]),("Reading enemies",[16,17]),("Leaks that players notice",[18]),
    ("Session length",[19]),("Parameters",[14]),("Saved results",[14]),("Stars and gifts",[15]),("Flow of play",[20])]
  guardBriefFlow aims 20 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 20)
end GamelibTest.FenLanterns
