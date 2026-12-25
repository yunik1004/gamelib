import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Probe

/-!
# The Night Conservatory | Rooms, clues and three endings

A child stays in a plant museum after closing time. The paintings of plants wake up.
The child finds Finch, a night cleaner who has lost their own name, and looks for a way out.

There are four zones with 23 rooms. One plan in meters gives the walls, the shut doors and the order of
the locks. Every zone ends in a one-way passage.
The child carries a flower with three petals. Each wound costs a petal and a vase restores all.
-/
namespace GamelibTest.NightConservatory
open Gamelib Blockout Gamelib.DesignDoc

inductive Room where
  | lobby | tickets | fountain | cloakroom | westGallery | vestibule
  | stairFoot | hands | seedLibrary | mirrors | moth | paleGate
  | emberLanding | portraits | nursery | office | corridor | emberExit
  | cellar | choice | boiler | vault | garden
  deriving DecidableEq, Repr, Hashable

inductive Clue where
  | tag | stub | petal | drained
  | key | book | lamp | mothGone | finch
  | keepsake | flame
  | named | gave | kept | burned | seed
  | together | remembered | alone
  deriving DecidableEq, Repr, Hashable
open Room Clue

/-! ## Rooms

The house has one floor. The first axis points east and the second north. The hall lies in the south,
the pale zone north of it, then the ember zone and the roots in the northwest. -/

def room (place : Room) (x y wide deep : Float) : Plan.Room Room := ⟨place,⟨x,y,0⟩,⟨wide,deep,3.5⟩⟩
def way (x y : Float) (needs without : List Clue := []) (into : Option Room := none) : Plan.Door Room Clue :=
  {at_ := ⟨x,y,0⟩, needs, without, into, width := 2}

def house : Plan Room Clue := {
  rooms := [
    -- A calm loop. The lobby shows three exits, so the player learns to choose a direction.
    room lobby 8 0 10 8,room tickets 18 0 8 8,room cloakroom 0 0 8 8,
    room westGallery 0 8 8 8,room fountain 8 8 10 8,room vestibule 18 8 8 8,
    -- A hub with three branches. Painted hands reach into the path to the key.
    room stairFoot 18 16 8 8,room hands 26 16 10 8,room seedLibrary 8 16 10 8,
    room mirrors 8 24 10 8,room moth 18 24 8 8,room paleGate 26 24 10 8,
    -- The flame wakes the portraits. The way back shuts and the long corridor opens.
    room emberLanding 26 32 10 8,room portraits 24 40 12 8,room nursery 14 40 10 8,
    room office 36 40 10 8,room corridor 4 48 42 4,room emberExit 4 40 10 8,
    -- The last zone.
    room cellar (-8) 40 12 8,room boiler (-20) 40 12 8,room choice (-8) 48 12 8,
    room vault (-20) 28 24 12,room garden (-8) 56 12 10]
  doors := [
    way 18 4,way 8 4,way 4 8,way 8 12,way 13 8,way 18 12 [drained],way 22 16 [] [] stairFoot,
    way 26 20,way 18 20 [key],way 13 24,way 22 24,way 26 28 [mothGone],way 31 32 [finch] [] emberLanding,
    way 31 40,way 24 44,way 36 44 [] [flame],way 41 48 [flame] [] corridor,way 9 48 [] [] emberExit,
    way 4 44 [] [] cellar,way (-8) 44,way (-2) 48,way (-2) 40 [burned],
    -- The gate for two asks for the seed. The narrow gate opens for a player who keeps the flower.
    way (-5) 56 [gave,seed] [] garden,way 1 56 [kept] [] garden] }

/-! ## Items and events -/

def museum : AreaMap Room Clue := {
  places := house.rooms.map (·.place)
  doors := house.links
  finds := [
    -- The coat tag shows how many petals the fountain wants. It also opens the petal case.
    ⟨cloakroom,tag,[],[]⟩, ⟨westGallery,petal,[tag],[]⟩, ⟨fountain,drained,[petal],[]⟩,
    ⟨tickets,stub,[],[]⟩,
    -- The book says that moths follow light. Only one mirror holds the lamp.
    ⟨hands,key,[],[]⟩, ⟨seedLibrary,book,[],[]⟩, ⟨mirrors,lamp,[book],[]⟩,
    ⟨moth,mothGone,[lamp],[]⟩, ⟨paleGate,finch,[],[]⟩,
    ⟨nursery,keepsake,[],[]⟩, ⟨office,flame,[],[]⟩,
    ⟨boiler,burned,[flame],[]⟩, ⟨vault,seed,[],[]⟩,
    -- The ticket stub and the keepsake together remind Finch of the name.
    ⟨choice,named,[stub,keepsake],[]⟩, ⟨choice,gave,[],[kept]⟩, ⟨choice,kept,[],[gave]⟩,
    ⟨garden,together,[gave],[named]⟩, ⟨garden,remembered,[gave,named],[]⟩, ⟨garden,alone,[kept],[]⟩] }

abbrev Spot := AreaMap.Spot Room Clue
def endings := [together,remembered,alone]
def ended (s : Spot) : Bool := endings.any s.held.contains
def finishes (m : AreaMap Room Clue) (goal : Spot → Bool) : Bool :=
  match m.walkthrough lobby goal 80 with | .found _ => true | _ => false
/-- No sequence of moves at all reaches this position. -/
def never (m : AreaMap Room Clue) (bad : Spot → Bool) : Bool := m.walkthrough lobby bad 80 == .unreachable
def noTrap (m : AreaMap Room Clue) : Bool :=
  match m.softlock lobby ended 80 with | .safe _ => true | _ => false

/-! ## Health -/

/-- The thorny petal teaches the player about wounds, and the first vase stands beside it at the fountain. The doll hurts
a child who waits. Painted hands, moths, the corridor, the boiler and the roots of the vault hurt the player too. -/
def wounds (s : Spot) : AreaMap.Act Room Clue → Nat
  | .take petal | .take keepsake | .go hands | .go corridor | .take seed => 1
  | .go moth => if s.held.contains mothGone then 0 else 1
  | .take burned => 2
  | _ => 0
def vases : List Room := [fountain,stairFoot,emberLanding,cellar]
/-- A vase works again on each visit. -/
def flower (petals : Nat) (vases : List Room) : AreaMap.Vital Room Clue where
  most := petals
  cost := wounds
  cure _ a := match a with | .go r => if vases.contains r then petals else 0 | .take _ | .via _ => 0
def survives (m : AreaMap Room Clue) (v : AreaMap.Vital Room Clue) : Bool :=
  match v.softlock m lobby v.most (fun s => ended s.1) 80 with | .safe _ => true | _ => false

/-! ## Chase

The player takes the flame at the east end of the office. The portraits break through the shut door
behind the player. They run faster than the player and tear one petal with each touch. -/

def body : Runner := {speed := 4, jump := 4}
def child : Fighter := {health := 3, damage := 0, speed := 4}
/-- The part of the house around some rooms. -/
def part (places : List Room) (held : List Clue) (more : List Solid := []) : Trek :=
  {level := {solids := ((house.only places).solids held ++ more).toArray, runner := body}}
def wing : Trek := part [office,corridor,emberExit] [flame]
def flameSpot : Vec := ⟨43,42,0⟩
def exitSpot : Vec := ⟨9,44,0⟩
def portrait (x : Float) : Foe := {
  patrol := {stops := #[⟨x,44,0⟩,⟨x+0.5,44,0⟩], period := 2, range := 12, cone := 180}, lose := 20, leash := 60
  fighter := {health := 99, damage := 1, reach := 1, windup := 0.2, recover := 1, speed := 4.2}}
/-- Leave after some seconds. -/
def escape (late : Float) : Clash :=
  wing.clash child [portrait 37] flameSpot (.visit [(flameSpot,late),(exitSpot,0)]) 40
def unhurt (c : Clash) : Bool := c.won && c.health == child.health

/-! ## Hiding

The Pale Gardener walks up and down the vault and looks between the shelves. Two shelves cut the view, and a cupboard stands behind
each of them. The seed lies at the west end. -/

def shelf (name : String) (x y0 y1 : Float) : Solid := {name, shape := .box ⟨0.6,y1-y0,3⟩, at_ := ⟨x,(y0+y1)/2,1.5⟩}
def shelves : List Solid := [shelf "east shelf" (-6) 32 40,shelf "west shelf" (-13) 32 40]
def cupboards : List Blockout.Zone := [⟨⟨-7.5,38,1⟩,⟨2,2,3⟩⟩,⟨⟨-14.5,38,1⟩,⟨2,2,3⟩⟩]
def door : Vec := ⟨-2,38,0⟩
def seedSpot : Vec := ⟨-18,38,0⟩
def gardener : Foe := {
  patrol := {
    stops := #[⟨-2,31,0⟩,⟨-9.5,31,0⟩,⟨-9.5,36,0⟩,⟨-9.5,31,0⟩,⟨-17,31,0⟩,⟨-9.5,31,0⟩], period := 30, range := 10, cone := 50}, lose := 3, leash := 40
  fighter := {health := 99, damage := 1, reach := 1.2, windup := 0.3, recover := 1, speed := 4.4}}
def vaultRun (start : Vec) (stops : List (Vec × Float)) (hides : List Blockout.Zone := cupboards) : Clash :=
  (part [vault,cellar] [burned] shelves).clash child [gardener] start (.visit stops) 90 1 [] hides

/-- Wait at the start, then hide in the cupboard between the shelves for some seconds. -/
def hide (from_ to : Vec) (first second : Float) (hides : List Blockout.Zone := cupboards) : Bool :=
  unhurt (vaultRun from_ [(from_,first),(⟨-7.5,38,0⟩,second),(to,0)] hides)

/-! ## Lessons

The night watch passes the cloakroom before anything can hurt the child. A wind-up doll in the nursery runs slower than
the child, so the child learns to run before the portraits come. -/

/-- The watch comes from the gallery, crosses the cloakroom and looks into the lobby. It takes a
child whom it catches back to the door. One lost point of health stands for this. -/
def watch : Foe := {
  patrol := {stops := #[⟨1.5,14,0⟩,⟨4,12,0⟩,⟨4,4,0⟩,⟨14,4,0⟩,⟨4,4,0⟩,⟨4,12,0⟩], period := 36, range := 9, cone := 60}, lose := 2, leash := 14
  fighter := {health := 99, damage := 1, reach := 1.4, windup := 0.3, recover := 2, speed := 3.6}}
/-- The coats hide the southwest corner of the cloakroom. -/
def coats : Solid := {name := "coats", shape := .box ⟨3.5,0.4,2⟩, at_ := ⟨1.9,2.4,1⟩}
def coatRack : Blockout.Zone := ⟨⟨1,1,1⟩,⟨2,2,3⟩⟩
def coatDoor : Vec := ⟨7.5,4,0⟩
/-- Hide behind the coats for some seconds, then walk to the gallery. -/
def watchRun (time : Float) (hides : List Blockout.Zone := [coatRack]) : Clash :=
  (part [lobby,cloakroom,westGallery] [] [coats]).clash child [watch] coatDoor (.visit [(⟨1,1,0⟩,time),(⟨4,11,0⟩,0)]) 60 1 [] hides
/-- The lamp lies behind one of four mirrors. A player looks behind each of them for two seconds. -/
def mirrorSpots : List Vec := [⟨9.5,25.5,0⟩,⟨9.5,30.5,0⟩,⟨16.5,30.5,0⟩,⟨16.5,25.5,0⟩]
def panes : List Solid := mirrorSpots.zipIdx.map fun (p,k) =>
  {name := s!"mirror {k+1}", shape := .box ⟨0.2,1.2,2⟩, at_ := p + ⟨if k < 2 then 0.8 else -0.8,0,1⟩}
def mirrorSearch : Clash :=
  (part [seedLibrary,mirrors] [] panes).clash child [] ⟨13,20,0⟩ (.visit (mirrorSpots.map ((·,2)))) 60
def doll : Foe := {
  patrol := {stops := #[⟨15.5,42,0⟩,⟨15.5,42.5,0⟩], period := 4, range := 12, cone := 180}, leash := 9
  fighter := {health := 99, damage := 1, reach := 1.1, windup := 0.5, recover := 1.5, speed := 2.8}}
/-- Take the keepsake and run to the portraits after some seconds. -/
def dollRun (late : Float) : Clash :=
  (part [nursery,portraits] []).clash child [doll] ⟨19,46,0⟩ (.visit [(⟨19,46,0⟩,late),(⟨30,44,0⟩,0)]) 40

/-! ## Walk through the walls of the plan -/

/-- Rooms that a walker reaches from the lobby on the solids of the whole house. -/
def walked (held : List Clue) : List Room :=
  house.reached {solids := (house.solids held).toArray, runner := body} lobby 60
/-- Rooms that the links reach without taking anything. -/
def linked (held : List Clue) : List Room :=
  let m : AreaMap Room Clue := {museum with finds := []}
  museum.places.filter fun r => match m.walkthrough lobby (·.place == r) 40 held with | .found _ => true | _ => false

/-! ## Rejected drafts -/

/-- The case had no lock, so a player could pass the fountain without its clue. -/
def openCase : AreaMap Room Clue :=
  {museum with finds := museum.finds.map fun f => if f.grants = petal then {f with needs := []} else f}
/-- The garden door did not ask for the seed, but the ending did. -/
def noSeed : AreaMap Room Clue := {museum with
  doors := museum.doors.map fun d => if d.dst = garden && d.needs = [gave,seed] then {d with needs := [gave]} else d
  finds := museum.finds.map fun f => if f.grants ∈ [together,remembered] then {f with needs := seed::f.needs} else f}

/-- Both corridor doors worked in both directions. Each return trip cost another petal. -/
def openCorridor : AreaMap Room Clue := {museum with doors := museum.doors ++
  [⟨corridor,office,[flame],[],[]⟩,⟨emberExit,corridor,[],[],[]⟩]}

/-! ## Flow of play. The times and the strain are estimates of the designer. -/

def flow : Flow := {slack := 10, beats := [
  {name := "Lobby after closing", seconds := 40, role := .story, strain := 1,
    story := "A child is alone in a plant museum at night.",
    art := ["lobby","night hum","footsteps"]},
  {name := "Ticket room", seconds := 15, role := .rest, strain := 1, reward := "a ticket stub",
    art := ["ticket desk","paper"]},
  {name := "Night watch in the cloakroom", seconds := 25, role := .teach, skill := "hide", strain := 3, reward := "a coat tag",
    art := ["coats","torch light","slow steps"]},
  {name := "Thorny petal", seconds := 15, role := .teach, skill := "flower and wounds", strain := 2, reward := "a paper petal",
    story := "A coat tag tells how many petals the fountain wants.",
    art := ["petal case","thorn","petal falls"]},
  {name := "Fountain with a vase", seconds := 30, role := .teach, skill := "use a clue", strain := 2, reward := "the way to the pale zone",
    art := ["fountain","water","vase"]},
  {name := "Foot of the stair", seconds := 15, role := .story, strain := 1,
    story := "The paintings are awake.",
    art := ["stair","vase","whispers"]},
  {name := "Painted hands", seconds := 40, role := .test, skill := "flower and wounds", strain := 5, reward := "a key",
    art := ["painted hands","petal falls"]},
  {name := "Vase at the stair", seconds := 15, role := .rest, strain := 1, reward := "all petals",
    art := ["vase","drip"]},
  {name := "Library", seconds := 25, role := .rest, strain := 2, reward := "a book",
    story := "Moths follow light.",
    art := ["book","dust"]},
  {name := "Mirrors", seconds := 45, role := .test, skill := "use a clue", strain := 4, reward := "a lamp",
    art := ["mirrors","lamp"]},
  {name := "Moth", seconds := 25, role := .test, skill := "use a clue", strain := 4, reward := "the way past the moth",
    art := ["moth","wings"]},
  {name := "Finch", seconds := 40, role := .story, strain := 1, reward := "a companion",
    story := "A night cleaner has lost their own name.",
    art := ["Finch","quiet theme"]},
  {name := "Doll in the nursery", seconds := 35, role := .teach, skill := "run from a hunter", strain := 4, reward := "a keepsake",
    story := "The keepsake belongs to somebody.",
    art := ["cradle","wind-up doll","clockwork"]},
  {name := "Office", seconds := 30, role := .story, strain := 2, reward := "a flame",
    story := "The portraits hate the flame.",
    art := ["desk","flame"]},
  {name := "Corridor chase", seconds := 15, role := .test, skill := "run from a hunter", strain := 8, reward := "the cellar",
    art := ["portraits","breaking door","chase music"]},
  {name := "Cellar vase", seconds := 30, role := .rest, strain := 1, reward := "all petals",
    art := ["vase","drip"]},
  {name := "Vault of the gardener", seconds := 60, role := .test, skill := "hide", strain := 7, reward := "a seed",
    story := "The gardener tends the roots.",
    art := ["gardener","cupboard","scissors"]},
  {name := "Last choice and garden", seconds := 60, role := .story, strain := 3, reward := "one of three endings",
    story := "The child can give or keep the flower.",
    art := ["garden","morning light","ending music"]}]}

/-- Seconds of a walk through the middles of rooms while the player holds some facts. -/
def walk (stops : List Room) (held : List Clue := [drained,key,mothGone,finch]) : Option Float :=
  match stops.map fun r => ((house.rooms.find? (·.place == r)).map Plan.Room.middle).getD {} with
  | [] => none
  | a :: rest =>
    let c := ({level := {solids := (house.solids held).toArray,runner := body}} : Trek).clash child [] a (.visit (rest.map ((·,0)))) 200
    if c.won then some c.time else none
/-- The time of each beat without a stop. The player also reads and thinks, so `slack` is high. -/
def measures : List Flow.Measure := [
  {beat := "Night watch in the cloakroom", best := some (watchRun 12).time},
  {beat := "Thorny petal", best := walk [cloakroom,westGallery]},
  {beat := "Fountain with a vase", best := walk [westGallery,fountain,vestibule]},
  {beat := "Painted hands", best := walk [stairFoot,hands,stairFoot]},
  {beat := "Mirrors", best := some mirrorSearch.time},
  {beat := "Moth", best := walk [mirrors,moth,paleGate]},
  {beat := "Doll in the nursery", best := (walk [emberLanding,portraits,nursery]).map (· + (dollRun 0).time)},
  {beat := "Corridor chase", best := some (escape 0).time},
  {beat := "Vault of the gardener", best := some
    ((vaultRun door [(door,5),(seedSpot,0)]).time + (vaultRun seedSpot [(seedSpot,25),(⟨-7.5,38,0⟩,12),(door,0)]).time)}]

/-! Broken versions. A sample that passes for them too would test nothing. -/

/-- All conditions of the doors or of the finds are gone. -/
def unlocked (doors finds : Bool) : AreaMap Room Clue := {museum with
  doors := if doors then museum.doors.map fun d => {d with needs := [],without := []} else museum.doors
  finds := if finds then museum.finds.map fun f => {f with needs := [],without := []} else museum.finds}
def broken : List (String × Bool) := [
  ("Two people must open the gate to the ember wing",
    never (unlocked true false) fun s => s.place == emberLanding && !s.held.contains finch),
  ("A door that ignores the seed leaves the player stuck",!noTrap museum),
  ("The player holds the clue before each puzzle opens",
    [(tag,drained),(book,mothGone),(finch,gave)].any fun (clue,puzzle) =>
      never (unlocked true true) fun s => s.held.contains puzzle && !s.held.contains clue),
  ("One visit never shows two endings",never (unlocked true true) fun s => 1 < (endings.filter s.held.contains).length),
  ("The name needs the stub and the keepsake",never (unlocked true true) fun s => s.held.contains remembered &&
    !(s.held.contains stub && s.held.contains keepsake)),
  ("Two petals are not enough",!survives museum (flower 3 vases)),
  ("Without the vase in the cellar four petals are not enough",!survives museum (flower 4 vases)),
  ("Two-way corridor doors let the player lose every petal",!survives museum (flower 3 vases)),
  ("The nursery is out of reach once the flame burns",never (unlocked true false) fun s => s.place == nursery && s.held.contains flame)]

def brief : List (Brief Nat) := [
  ⟨1,"Room plans",[``house,``walked],[
    .sample "No rooms overlap and each door joins two rooms" (house.issues == []),
    .sample "The plan holds 23 rooms" (museum.places.length == 23),
    .sample "The walls stop a walker where the links stop the player"
      ([[],[drained,key,mothGone,finch]].all fun held => (linked held).length != 23 && walked held == linked held)]⟩,
  ⟨2,"Links, locks and items",[``museum],[
    .sample "Every lock uses a clue that the museum contains" (museum.issues == [])]⟩,
  ⟨3,"Way out",[``finishes],[
    .sample "The player can leave the museum" (finishes museum ended),
    .sample "Two people must open the gate to the ember wing"
      (never museum fun s => s.place == emberLanding && !s.held.contains finch)]⟩,
  ⟨4,"Dead ends",[``noTrap],[
    .sample "An ending stays reachable after every sequence of moves" (noTrap museum),
    .sample "A door that ignores the seed leaves the player stuck" (!noTrap noSeed)]⟩,
  ⟨5,"Clues before puzzles",[``never],[
    .sample "The player holds the clue before each puzzle opens"
      ([(tag,drained),(book,mothGone),(finch,gave)].all fun (clue,puzzle) =>
        never museum fun s => s.held.contains puzzle && !s.held.contains clue),
    .sample "An open case lets the player skip the coat tag"
      (finishes openCase fun s => s.held.contains drained && !s.held.contains tag),
    .review "Ask new players to explain the fountain and the mirrors. Record who guesses."]⟩,
  ⟨6,"Endings",[``endings,``museum],[
    .sample "Each ending has a route" (endings.all fun e => finishes museum (·.held.contains e)),
    .sample "One visit never shows two endings"
      (never museum fun s => 1 < (endings.filter s.held.contains).length),
    .sample "The name needs the stub and the keepsake"
      (never museum fun s => s.held.contains remembered &&
        !(s.held.contains stub && s.held.contains keepsake))]⟩,
  ⟨7,"Flower and vases",[``wounds,``flower],[
    .sample "Three petals are enough after every sequence of moves" (survives museum (flower 3 vases)),
    .sample "Two petals are not enough" (!survives museum (flower 2 vases)),
    .sample "Without the vase in the cellar four petals are not enough"
      (!survives museum (flower 4 [fountain,stairFoot,emberLanding])),
    .sample "Two-way corridor doors let the player lose every petal"
      (!survives openCorridor (flower 3 vases)),
    .review "Watch new players at the painted hands. Check that they understand each lost petal."]⟩,
  ⟨8,"Chase",[``portrait,``escape],[
    .sample "The nursery is out of reach once the flame burns"
      (never museum fun s => s.place == nursery && s.held.contains flame),
    .sample "A player who leaves at once escapes unhurt" (unhurt (escape 0)),
    .sample "Two lost seconds cost one petal" (let c := escape 2; c.won && c.health == 2),
    .sample "Four lost seconds cost all petals" ((escape 4).health ≤ 0),
    .review "Play the corridor with sound. Check that the first turn shows the way out."]⟩,
  ⟨9,"Hiding in the vault",[``cupboards,``vaultRun,``gardener],[
    .sample "The solids are valid" ((part [vault,cellar] [burned] shelves).level.issues == []),
    .sample "A player who starts at a good moment takes the seed unhurt" (hide door seedSpot 5 0),
    .sample "Another start costs a petal" (!hide door seedSpot 0 0),
    .sample "On the way out the cupboard saves a player whom the open room does not"
      (hide seedSpot door 25 12 && !hide seedSpot door 25 12 []),
    .review "Play the vault. Check that players find the first cupboard before the gardener turns."]⟩,
  ⟨10,"Lessons",[``watch,``watchRun,``doll,``dollRun],[
    .sample "The solids of the first rooms are valid" ((part [lobby,cloakroom,westGallery] [] [coats]).level.issues == []),
    .sample "The watch does not see a child who waits behind the coats until it has passed"
      ([10,12].all fun time => let c := watchRun time; unhurt c && c.chased == []),
    .sample "The watch catches a child who leaves the coats at once" (!unhurt (watchRun 0)),
    .sample "A child who runs from the doll within a second is unhurt" ([0,1].all fun late => unhurt (dollRun late)),
    .sample "A child who waits for six seconds keeps a petal" (let c := dollRun 6; c.won && 0 < c.health && c.health < 3),
    .review "Watch whether new players hide behind the coats and run from the doll without a hint."]⟩,
  ⟨11,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The simulation contradicts no time and no strain" ((flow.clashes measures).isEmpty),
    .review "Play the whole map with a new player. Record the time, the strain and the next wish at each beat."]⟩]

/-! ## Aims. No person has played this map yet, so no aim is confirmed. -/

/-- The version of the values that a play test depends on. -/
def version : String := Brief.version (house,portrait 37,gardener,watch,doll,child)
/-- The result was known first. -/
def fit : Brief.Basis := .fitted "The limit repeats a result of the simulation."
def aims : List (Brief.Aim Nat) := [
  ⟨1,"Remembers the rooms and draws the plan in mind.",[],[]⟩,
  ⟨2,"Feels that each closed door has a reason nearby.",[
    .limit "Every lock uses a clue that the museum contains" (.derived [``museum] "A lock without a clue ends the game.")],[]⟩,
  ⟨3,"Wants to leave together with Finch.",[
    .limit "The player can leave the museum" (.derived [``museum] "The story needs an end."),
    .limit "Two people must open the gate to the ember wing" (.derived [``museum] "Finch must matter before the chase.")],[]⟩,
  ⟨4,"Explores without fear of a broken save.",[
    .limit "An ending stays reachable after every sequence of moves" (.derived [``museum] "A long story with few saves must not end in a trap.")],[]⟩,
  ⟨5,"Solves a puzzle from a clue and does not guess.",[
    .limit "The player holds the clue before each puzzle opens" (.derived [``museum] "A guess must not replace the clue.")],[]⟩,
  ⟨6,"Sees the ending as a result of an own choice.",[
    .limit "Each ending has a route" (.derived [``endings,``museum] "The story promises three endings."),
    .limit "One visit never shows two endings" (.derived [``endings] "An ending is a result of one choice.")],[]⟩,
  ⟨7,"Fears for the flower and is glad about each vase.",[
    .limit "Three petals are enough after every sequence of moves" fit,
    .limit "Two petals are not enough" fit],[]⟩,
  ⟨8,"Panics for a moment, then sees the way.",[
    .limit "The nursery is out of reach once the flame burns" (.derived [``museum] "The way back must be shut."),
    .limit "A player who leaves at once escapes unhurt" (.derived [``child,``portrait] "The chase must be fair."),
    .limit "Two lost seconds cost one petal" fit,
    .limit "Four lost seconds cost all petals" fit],[]⟩,
  ⟨9,"Holds the breath in a cupboard.",[
    .limit "The solids are valid" (.derived [``shelves] "Each solid needs a positive size."),
    .limit "A player who starts at a good moment takes the seed unhurt" fit,
    .limit "Another start costs a petal" fit,
    .limit "On the way out the cupboard saves a player whom the open room does not" fit],[]⟩,
  ⟨10,"Learns to hide and to run where a mistake is cheap.",[
    .limit "The watch does not see a child who waits behind the coats until it has passed" fit,
    .limit "The watch catches a child who leaves the coats at once" (.derived [``watch] "A blind watch gives no reason to hide."),
    .limit "A child who runs from the doll within a second is unhurt" (.derived [``doll,``child] "The doll is slower than the child."),
    .limit "A child who waits for six seconds keeps a petal" fit],[]⟩,
  ⟨11,"Always knows a next wish and gets a rest after each peak.",[],flow.gaps ++ (flow.clashes measures).map (·.describe)⟩]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 11) rows
  guardBriefSamples rows ``brief (broken := broken)
    (tools := [``never,``finishes,``noTrap,``survives,``measures])
  guardBriefMap rows (Brief.MapTopic.rooms ++ Brief.MapTopic.danger ++ Brief.MapTopic.direction) [("Flow of play",[11]),("Room plan",[1]),("Links and locks",[2]),
    ("Complete route",[3]),("Dead ends",[4]),("Clues before puzzles",[5]),("Endings",[6]),("Health",[7]),("Chase",[8,10]),("Hiding",[9,10])]
  guardBriefFlow aims 11 flow measures
  guardBriefAims rows aims version (admitted := List.range' 1 11)
end GamelibTest.NightConservatory
