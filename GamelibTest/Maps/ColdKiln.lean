import Gamelib.Interaction.Menu
import Gamelib.Presentation.Sequence
import Gamelib.Presentation.Staging
import Gamelib.Simulation.CaseFile
import Gamelib.Simulation.Dialogue
import Gamelib.Simulation.Standing
import Gamelib.Space.AreaMap.Hint
import Gamelib.Space.Blockout.Scout
import Gamelib.Tactic.Brief.Interfaces
import Gamelib.Tactic.Brief.Maps
import Gamelib.Tactic.Brief.Mysteries
import Gamelib.Tactic.Brief.Probe
import Gamelib.Verification.DialogueEndings
import Gamelib.Verification.DialogueKnowledge
import Gamelib.Verification.DialogueStory
import Gamelib.Verification.DialogueText
import Gamelib.Verification.Disclosure.Proofs
import Gamelib.Verification.Save.Loss

/-!
# The Cold Kiln | One night, five people and three endings

The potter Ansel Vell dies in the glaze room while the great kiln burns. Ines Quill, who checks claims for an
insurance office, has one night and one morning. The player searches eight rooms, takes statements, finds lies, joins
facts and names the culprit in front of all.

Times are minutes after eight in the evening, lengths are meters.
-/
namespace GamelibTest.ColdKiln
open Gamelib Blockout Gamelib.DesignDoc

inductive Person where | ansel | odile | bram | tomas | rhea | ines
  deriving DecidableEq, Repr, Hashable
inductive Room where | office | hall | kitchen | glaze | kiln | yard | boathouse | loft
  deriving DecidableEq, Repr, Hashable
open Person Room

/-! ## Rooms -/

def room (place : Room) (x y wide deep : Float) : Plan.Room Room := ⟨place,⟨x,y,0⟩,⟨wide,deep,3.2⟩⟩

inductive Fact where
  -- Things that the player finds.
  | key | soot | cup | chain | stain | ledger | log | lampOil | rope | crumbs | letter | ash
  -- Statements.
  | odileHall | bramYard | tomasLoft | rheaHall | tomasWindow
  -- Lies that the player has exposed, and conclusions from two facts.
  | tomasLied | rheaLied | odileLied | gas | hour | forged
  | morning | assembly
  -- What the player does with the secret of Tomas.
  | told | kept
  | blamedBram | blamedRhea | blamedTomas
  | justice | mercy | shame
  deriving DecidableEq, Repr, Hashable
open Fact

def way (x y : Float) (needs : List Fact := []) : Plan.Door Room Fact := {at_ := ⟨x,y,0⟩, needs}
def house : Plan Room Fact where
  rooms := [room office 0 0 6 8,room hall 6 0 10 8,room kitchen 16 0 8 8,
    room glaze 0 8 8 8,room kiln 8 8 8 8,room yard 16 8 12 8,room boathouse 16 16 8 6,room loft 0 16 16 6]
  doors := [way 6 4,way 16 4,way 12 8,way 8 12 [key],way 16 12,way 20 8,way 20 16 [morning],way 12 16]
/-- The kitchen window. Through it Tomas looks into the yard. -/
def windows : List Plan.Window := [{at_ := ⟨22.4,8,1⟩, width := 1.6}]

/-! ## The night. This table is the truth of the case. -/

/-- The walls of the plan with all doors open. The walk time comes from them. A person walks 1.2 meters in a second. -/
def ground : Blockout := {solids := (house.solids [key,morning]).toArray}
def paces : List (Room × Room × Nat) := house.paces ground
/-- It rains, and everybody shuts the doors. So a person sees into another room only through a window. -/
def views : List (Room × Room) := [(kitchen,yard),(yard,kitchen)]
def shut : Blockout := {solids := (({house with doors := []} : Plan Room Fact).solidsWith windows).toArray}
def night : CaseFile Person Room where
  travel := Plan.ticks paces
  sees := fun a b => views.contains (a,b)
  night := [
    ⟨ansel,office,0,60⟩,⟨ansel,hall,62,70⟩,⟨ansel,glaze,72,120⟩,
    ⟨odile,kitchen,0,58⟩,⟨odile,office,61,80⟩,⟨odile,kiln,84,92⟩,⟨odile,hall,94,150⟩,
    ⟨bram,kiln,0,80⟩,⟨bram,yard,82,100⟩,⟨bram,kiln,102,150⟩,
    ⟨tomas,loft,0,78⟩,⟨tomas,kitchen,80,98⟩,⟨tomas,loft,101,150⟩,
    ⟨rhea,hall,0,78⟩,⟨rhea,yard,80,82⟩,⟨rhea,boathouse,84,110⟩,⟨rhea,hall,113,150⟩]

/-- Someone shuts the damper in these minutes. Before, Bram heard Ansel call for wood. Later, the gas had no time to kill. -/
def deed : CaseFile.Deed Room := ⟨kiln,82,98,4⟩
def culprit : Person := odile
def theDeed : Stay Person Room := ⟨odile,kiln,84,92⟩
/-- The first draft left all doors open. -/
def watched : List (Person × Nat) := let l := house.views ground; {night with sees := fun a b => l.contains (a,b)}.onlookers theDeed
/-- The things that show the means and the motive of each person. -/
def suspects : List (CaseFile.Suspect Fact Person) := [⟨odile,[stain],[ledger,letter]⟩,⟨bram,[chain],[]⟩,⟨tomas,[],[crumbs]⟩,⟨rhea,[],[rope]⟩]

/-! ## What people say and what things show

A `Stay` is also a claim: this person was in this room for the whole time. A lie names the secret that it hides. -/

abbrev Said := CaseFile.Statement Fact Person Room
def statements : List Said := [
  {key := odileHall, speaker := odile, claim := ⟨odile,hall,82,150⟩, kind := .lie "She shut the damper."},
  {key := bramYard, speaker := bram, claim := ⟨bram,yard,82,100⟩},
  {key := tomasLoft, speaker := tomas, claim := ⟨tomas,loft,0,150⟩, kind := .lie "He takes bread for his brothers."},
  {key := rheaHall, speaker := rhea, claim := ⟨rhea,hall,0,150⟩, kind := .lie "She loads clay without paying the toll."},
  {key := tomasWindow, speaker := tomas, claim := ⟨rhea,yard,80,82⟩, source := .saw}]
/-- Things that prove where somebody was. -/
def traces : List (Fact × Stay Person Room) := [(stain,⟨odile,kiln,85,91⟩),(lampOil,⟨bram,yard,82,99⟩),(rope,⟨rhea,boathouse,85,108⟩),(crumbs,⟨tomas,kitchen,82,97⟩)]

/-- What the game accepts when the player lays one fact against a statement, with the lie that it exposes. -/
def accepted : List (Fact × Fact × Fact) := [(odileHall,stain,odileLied),(rheaHall,rope,rheaLied),(rheaHall,tomasWindow,rheaLied),(tomasLoft,crumbs,tomasLied)]
def pairFaults (pairs : List (Fact × Fact × Fact)) : List (CaseFile.PairFault Fact) :=
  night.pairFaults statements traces (pairs.map fun (s,f,_) => (s,f))

/-! ## Every possible solution. A clue rules out solutions, and only the player joins them. -/

inductive Means where | gas | poison | blow deriving DecidableEq, Repr
inductive Motive where | ledger | recipe | debt deriving DecidableEq, Repr
structure Solution where
  who : Person
  means : Means
  motive : Motive
  /-- The hour of the deed: before 82, between 82 and 98, later. -/
  hour : Nat
  deriving DecidableEq, Repr
def solutions : List Solution := (suspects.map (·.who)).flatMap fun who => [Means.gas,.poison,.blow].flatMap fun means =>
  [Motive.ledger,.recipe,.debt].flatMap fun motive => [0,1,2].map fun hour => ⟨who,means,motive,hour⟩
def truth : Solution := ⟨culprit,.gas,.ledger,1⟩

/-- The solution agrees with the clue. -/
def fits (f : Fact) (s : Solution) : Bool := match f with
  | .soot => s.means == .gas || s.means == .poison
  | .cup => s.means != .poison
  | .chain => s.means != .gas || s.hour != 0
  | .log => s.hour == 1
  | .ledger => s.motive != .recipe
  | .ash | .letter => s.motive == .ledger
  -- Only Odile and Tomas write with violet ink.
  | .stain => s.who == odile || s.who == tomas
  | f => match traces.lookup f with
    -- The known stay leaves this person no time for the deed in its hour.
    | some c => s.hour != 1 || night.chance [c] deed s.who
    | none => true
def clues : List Fact := [key,soot,cup,chain,stain,ledger,log,lampOil,rope,crumbs,letter,ash]
/-- Solutions that agree with all these clues. -/
def left (l : List Fact) : List Solution := Disclosure.possible fits id solutions l truth
/-- The smallest sets of clues that leave one solution. No other set is smaller, and none is missing. -/
def proofs (clues : List Fact) : List (List Fact) := Needed.smallest (Disclosure.settles fits id solutions truth) clues
/-- Clues that each proof needs. -/
def vital : List Fact := Needed.vital (Disclosure.settles fits id solutions truth) clues
theorem proofs_complete {l : List Fact} (sub : ∀ f ∈ l, f ∈ clues) (yes : Disclosure.settles fits id solutions truth l = true) :
    ∃ r ∈ proofs clues, ∀ f ∈ r, f ∈ l :=
  Needed.smallest_complete (Disclosure.settles_monotone _ _ _ _ (by decide)) sub yes

/-! ## The inquiry

`AreaMap` holds the doors, the finds, the talks and the conclusions as facts that the player gains. A conclusion needs
no place, so `anywhere` offers it in each room. -/

def everywhere (grants : Fact) (needs : List Fact) : List (AreaMap.Find Room Fact) :=
  (⟨hall,grants,needs,[]⟩ : AreaMap.Find Room Fact).anywhere (house.rooms.map (·.place))
def endings : List Fact := [justice,mercy,shame]
def blames : List Fact := [blamedBram,blamedRhea,blamedTomas]
def finds : List (AreaMap.Find Room Fact) := [
    -- The night. The key lies in a bowl in the hall.
    ⟨hall,key,[],[]⟩,⟨glaze,soot,[],[]⟩,⟨glaze,cup,[],[]⟩,⟨kiln,chain,[],[]⟩,⟨kiln,stain,[chain],[]⟩,⟨kiln,log,[],[]⟩,
    -- The constable has the kiln cleaned in the morning, so the ash is gone then.
    ⟨kiln,ash,[],[morning]⟩,
    ⟨yard,lampOil,[bramYard],[]⟩,⟨kitchen,crumbs,[],[]⟩,⟨office,ledger,[],[]⟩,⟨office,odileHall,[],[]⟩,⟨yard,bramYard,[],[]⟩,
    ⟨loft,tomasLoft,[],[]⟩,⟨hall,rheaHall,[],[]⟩,
    ⟨hall,morning,[soot,odileHall,bramYard,tomasLoft,rheaHall],[]⟩,
    -- The morning. The post boat brings a letter, and the ebb opens the boathouse.
    ⟨hall,letter,[morning],[]⟩,⟨boathouse,rope,[],[]⟩,
    -- Tomas talks when his lie is out. The player tells Bram or keeps the secret.
    ⟨loft,tomasWindow,[tomasLied],[]⟩,⟨yard,told,[tomasLied],[kept]⟩,⟨loft,kept,[tomasLied],[told]⟩,
    ⟨hall,assembly,[morning,cup,gas,hour,odileLied,forged,rheaLied,lampOil,tomasLied],[]⟩,
    ⟨hall,blamedBram,[assembly],[]⟩,⟨hall,blamedRhea,[assembly],[]⟩,⟨hall,blamedTomas,[assembly],[]⟩,
    ] ++
  -- Two wrong names end the case, so a right name needs two innocents without blame.
  (⟨hall,shame,[],[]⟩ : AreaMap.Find Room Fact).needsOf 2 blames ++
  (⟨hall,justice,[assembly],[]⟩ : AreaMap.Find Room Fact).lacksOf 2 blames ++
  (⟨hall,mercy,[assembly,kept],[]⟩ : AreaMap.Find Room Fact).lacksOf 2 blames ++
  (accepted.flatMap fun (s,f,lie) => everywhere lie [s,f]) ++
  everywhere gas [soot,chain] ++ everywhere hour [log,chain] ++ everywhere forged [ledger,ash] ++ everywhere forged [ledger,letter]
/-- The game is over after an ending. -/
def inquiry : AreaMap Room Fact := ({places := house.rooms.map (·.place), doors := house.links, finds} : AreaMap Room Fact).ending endings

/-! The map has about half a million positions, because the player can find free things in each order. `AreaMap.reaches?` and
`AreaMap.alwaysReaches?` take free things at once. Their answers hold for each order of moves. -/

abbrev Aim := AreaMap.Goal Room Fact
def truthful : Aim := {facts := [[justice],[mercy]]}
def ended : Aim := {facts := endings.map ([·])}
def twice : Aim := {facts := AreaMap.combos 2 endings}
/-- Every sequence of moves keeps a way to the goal. -/
def noTrap (m : AreaMap Room Fact) (goal : Aim) : Bool := m.alwaysReaches? office goal == some true
def trap (m : AreaMap Room Fact) (goal : Aim) : Bool := m.alwaysReaches? office goal == some false
def never (m : AreaMap Room Fact) (goal : Aim) : Bool := m.reaches? office goal == some false
def finishes (m : AreaMap Room Fact) (goal : Aim) : Bool := m.reaches? office goal == some true
/-- The player blames nobody wrongly. -/
def careful : AreaMap Room Fact := inquiry.losing (shame :: blames)
/-- Only an ending takes these things away. -/
def lasting (l : List Fact) : Bool := inquiry.finds.all fun f => !l.contains f.grants || f.without.all endings.contains
/-- The first draft had no letter, so the case was lost with the ash. -/
def noLetter : AreaMap Room Fact := careful.losing [letter]

/-- Things without which no player reaches the truth. -/
def needed (m : AreaMap Room Fact) (f : Fact) : Bool := never (m.losing [f]) truthful

/-! ## Text. The columns are English and German. A native speaker must review them. -/

inductive Lang where | en | de deriving DecidableEq, Repr, Hashable
def table : List (String × String × String) := [
  ("odileHall","I sat in the hall from supper until they found him. Ask anyone who can keep a clock.","Ich saß vom Abendessen an in der Halle, bis man ihn fand. Fragen Sie jeden, der eine Uhr lesen kann."),
  ("bramYard","I split wood in the yard. My lamp burned the whole time.","Ich habe im Hof Holz gehackt. Meine Lampe brannte die ganze Zeit."),
  ("tomasLoft","I slept in the loft. All night. I heard nothing.","Ich habe auf dem Boden geschlafen. Die ganze Nacht. Ich habe nichts gehört."),
  ("rheaHall","I waited in the hall for my contract. It was a long and dull evening.","Ich habe in der Halle auf meinen Vertrag gewartet. Es war ein langer und öder Abend."),
  ("tomasWindow","I was in the kitchen, and I saw the buyer cross the yard. She carried a rope.","Ich war in der Küche und sah die Käuferin über den Hof gehen. Sie trug ein Seil."),
  ("soot","His lips are gray, and there is no wound. The room smells of the kiln.","Seine Lippen sind grau, und es gibt keine Wunde. Der Raum riecht nach dem Ofen."),
  ("cup","The tea is cold, and the fish in the bowl got the rest of it. The fish is well.","Der Tee ist kalt, und der Fisch im Glas bekam den Rest. Dem Fisch geht es gut."),
  ("chain","Somebody has pulled the damper chain. The dust is gone from two links.","Jemand hat an der Kette der Klappe gezogen. Von zwei Gliedern ist der Staub weg."),
  ("stain","A violet stain on the chain, still soft.","Ein violetter Fleck auf der Kette, noch weich."),
  ("log","The heat dropped at half past nine and came back twenty minutes later.","Um halb zehn fiel die Hitze und kam zwanzig Minuten später zurück."),
  ("letter","Dear Miss Quill, my books are false, and I did not write them.","Liebe Frau Quill, meine Bücher sind falsch, und ich habe sie nicht geführt."),
  ("open","Nobody leaves this room until the kiln is cold.","Niemand verlässt diesen Raum, bis der Ofen kalt ist."),
  ("tomasKept","She knows about me, and she said nothing. Listen to her.","Sie weiß von mir und hat geschwiegen. Hört ihr zu."),
  ("tomasTold","I have no work here any more. I only want to hear the end.","Ich habe hier keine Arbeit mehr. Ich will nur das Ende hören."),
  ("who","One of you pulled the chain. It was","Einer von euch hat an der Kette gezogen. Es war"),
  ("nameOdile","Odile Vell","Odile Vell"),("nameBram","Bram, the kiln master","Bram, der Brennmeister"),("nameRhea","Rhea, the buyer","Rhea, die Käuferin"),
  ("bramHurt","I stood in the rain and split your wood. Look at my lamp.","Ich stand im Regen und hackte euer Holz. Seht euch meine Lampe an."),
  ("bramBread","First the boy and his bread, now me. Who is next?","Erst der Junge und sein Brot, jetzt ich. Wer kommt als Nächstes?"),
  ("rheaHurt","I cheated the harbor, not the potter. The rope proves it.","Ich habe den Hafen betrogen, nicht den Töpfer. Das Seil beweist es."),
  ("proof","A bold word. Show me one thing that puts me at the kiln.","Ein kühnes Wort. Zeigen Sie mir eine Sache, die mich an den Ofen stellt."),
  ("layStain","The violet stain","Der violette Fleck"),("layLetter","The letter","Der Brief"),("layCup","The cup","Die Tasse"),("layLog","The kiln book","Das Ofenbuch"),
  ("weak","My brother wrote many letters. A letter pulls no chain.","Mein Bruder schrieb viele Briefe. Ein Brief zieht an keiner Kette."),
  ("weakCup","I poured the tea, and I drank from the same pot. Ask the fish.","Ich goss den Tee ein und trank aus derselben Kanne. Fragen Sie den Fisch."),
  ("weakLog","The book knows the hour. It does not know my name.","Das Buch kennt die Stunde. Meinen Namen kennt es nicht."),
  ("broken","My pen leaks. It always did. I only wanted him to sleep until I had the page.","Meine Feder tropft. Das tat sie immer. Er sollte nur schlafen, bis ich die Seite hatte."),
  ("why","He would have sold the house for the truth. What will you write?","Er hätte das Haus für die Wahrheit verkauft. Was werden Sie schreiben?"),
  ("writeAll","Everything","Alles"),("writeKind","Everything, and that you opened it again","Alles, und dass Sie sie wieder geöffnet haben"),
  ("justice","The report has nine pages. The kiln at Vell stays cold.","Der Bericht hat neun Seiten. Der Ofen von Vell bleibt kalt."),
  ("mercy","The report has ten pages. The last one is about the boy who runs the kiln now.","Der Bericht hat zehn Seiten. Die letzte handelt von dem Jungen, der jetzt den Ofen führt."),
  ("shame","They believe nobody now, and me least of all. The boat leaves at noon.","Sie glauben jetzt niemandem, und mir am wenigsten. Das Boot fährt am Mittag.")]
def words : Localization Lang String String where
  locales := [.en,.de]
  keys := table.map (·.1)
  parameters := fun _ => []
  entries := table.flatMap fun (k,en,de) => [((Lang.en,k),[.literal en]),((.de,k),[.literal de])]
def say (l : Lang) (k : String) : String := match table.lookup k with | some (en,de) => if l == .en then en else de | none => k

/-! ## The last scene -/

inductive Node where | open_ | tomas | who | bram | rhea | proof | weak | weakCup | weakLog | broken | why | justice | mercy | shame
  deriving DecidableEq, Repr, Hashable
inductive Choice where | odile | bram | rhea | stain | letter | cup | log | all | kind
  deriving DecidableEq, Repr, Hashable
def choices : List Choice := [.odile,.bram,.rhea,.stain,.letter,.cup,.log,.all,.kind]
/-- `secret` is true if the player told nobody about the bread. -/
structure Mind where
  secret : Bool
  blamed : List Person := []
  /-- Things that proved nothing. After the second one nobody listens any more. -/
  tried : List Choice := []
  deriving DecidableEq, Repr, Hashable

/-- With `careless`, Bram speaks about the bread even if nobody told him. -/
def finale (secret : Bool) (careless : Bool := false) : Dialogue.Script (Node × Mind) Unit Choice Person String Fact Empty :=
  let blame (who : Person) (a : Choice) (label : String) (next : Node) (s : Mind) : Dialogue.Reply Node Mind Choice String Empty :=
    ⟨a,label,if s.blamed.isEmpty then next else .shame,[Effect.require fun s => !s.blamed.contains who,Effect.update fun s => {s with blamed := who :: s.blamed}]⟩
  let lay (a : Choice) (label : String) (next : Node) (s : Mind) : Dialogue.Reply Node Mind Choice String Empty :=
    ⟨a,label,if s.tried.isEmpty then next else .shame,[Effect.require fun s => !s.tried.contains a,Effect.update fun s => {s with tried := a :: s.tried}]⟩
  .contextual .open_ {secret} fun n s => match n with
    | .open_ => .line ines "open" .tomas
    | .tomas => .line Person.tomas (if s.secret then "tomasKept" else "tomasTold") .who
    | .who => .menu ines "who" [⟨.odile,"nameOdile",.proof,[]⟩,blame Person.bram .bram "nameBram" .bram s,blame Person.rhea .rhea "nameRhea" .rhea s]
    | .bram => .line Person.bram (if s.secret && !careless then "bramHurt" else "bramBread") .who
    | .rhea => .line Person.rhea "rheaHurt" .who
    | .proof => .menu Person.odile "proof" [⟨.stain,"layStain",.broken,[]⟩,lay .letter "layLetter" .weak s,lay .cup "layCup" .weakCup s,lay .log "layLog" .weakLog s]
    | .weak => .line Person.odile "weak" .proof
    | .weakCup => .line Person.odile "weakCup" .proof
    | .weakLog => .line Person.odile "weakLog" .proof
    | .broken => .line Person.odile "broken" .why
    | .why => .menu Person.odile "why" [⟨.all,"writeAll",.justice,[]⟩,⟨.kind,"writeKind",.mercy,[Effect.require fun s => s.secret]⟩]
    | .justice => .ending ines "justice" Fact.justice
    | .mercy => .ending ines "mercy" Fact.mercy
    | .shame => .ending ines "shame" Fact.shame

/-- Bram speaks about the bread, but nobody told him. -/
def leak (d : Dialogue.Script (Node × Mind) Unit Choice Person String Fact Empty) : Bool :=
  match d.auditKnowledgeAt (fun s _ _ => !s.1.2.secret) (fun p key => if p == bram && key == "bramBread" then [(Fact.told,true)] else []) 20 with
  | .found _ => true | _ => false

abbrev Scene := Dialogue.Script (Node × Mind) Unit Choice Person String Fact Empty
def plays (secret : Bool) : List (Dialogue.Play Choice String Fact) := ((finale secret).plays? 16).getD []
def scenes : List (Dialogue.Play Choice String Fact) := plays true ++ plays false
def weight (l : Lang) (key : String) : Nat := Dialogue.wordCount (say l key)
/-- Seconds for a slow reader. -/
def reading (l : Lang) (p : Dialogue.Play Choice String Fact) : Rat := Dialogue.readingTime (p.words (weight l)) (p.inputs.length+1)
/-- Words that only one of the two choices about the bread shows. -/
def changed : Nat := ((Dialogue.Play.only (plays true) (plays false) ++ Dialogue.Play.only (plays false) (plays true)).map (weight .en)).sum
/-- The share of the different words that one play shows, from the poorest to the richest play. -/
def share : Option (Rat × Rat) := Dialogue.Play.shares? (weight .en) scenes
def luck (secret : Bool) : Option Rat := (finale secret).luck? (· != shame)

/-! ## Screens of the notebook -/

def tok {A : Type} (name : String) (value : A) (means : String) : Menu.Token A := ⟨name,value,means⟩
def style : Menu.Style where
  colors := [tok "ink" ⟨24,20,28⟩ "text",tok "paper" ⟨244,236,214⟩ "the page",tok "violet" ⟨88,40,150⟩ "a statement",tok "rust" ⟨150,62,20⟩ "a thing",tok "night" ⟨20,26,44⟩ "the ground"]
  faces := [tok "body" {size := 40, narrow := 14/25} "speech",tok "note" {size := 32, narrow := 14/25} "names"]
def look : Menu.Look := style.look
def talkScreen (l : Lang) (who key : String) : Menu.Screen where
  name := key
  width := 1920
  back := .flat "night"
  elements := [
    {name := "speaker", shape := .box 120 730 640 70, fill := .flat "rust", order := 1, labels := [{text := who, face := "note", ink := "paper", at_ := ⟨140,745⟩, width := 600}]},
    {name := "text", shape := .box 120 810 1680 200, fill := .flat "paper", order := 2, labels := [{text := say l key, face := "body", ink := "ink", at_ := ⟨150,830⟩, width := 1620, lines := 3}]}]
def textPlan : Dialogue.TextPlan (Node × Mind) Unit Choice Lang String String where
  catalog := words.prepare
  locales := [.en,.de]
  value := fun _ _ _ _ => none
  measure := fun _ _ _ s => ((style.face? "body").bind fun f => (Menu.Breaks.spaces.wrap f 1620 s).map List.length).getD 99
  limit := fun _ _ row => if row.action.isSome then 1 else 3

def act (n : String) : Menu.Entry := {name := n, does := .act n}
/-- The book with all things and statements in it. Without `whole`, a player cannot lay one statement against another one. -/
def book (whole : Bool := true) : Menu.Nav where
  roots := ["scene"]
  pages := [
    {name := "scene", entries := [act "look",act "talk"], keys := [(.key "book",{name := "book", does := .go "words"})], closes := false},
    {name := "words", entries := statements.map fun s => {name := reprStr s.key, does := .go "things"}, keys := [(.key "next",{name := "people", does := .turn "people"})]},
    {name := "things", entries := (clues ++ if whole then statements.map (·.key) else []).map fun c => act (reprStr c), columns := 4},
    {name := "people", entries := suspects.map fun p => act (reprStr p.who), keys := [(.key "next",{name := "words", does := .turn "words"})]}]
/-- Presses for the pair that is the farthest away in the book. -/
def farthest (book : Menu.Nav) : Option Nat := (accepted.map fun (s,c,_) =>
  let i := (statements.findIdx? (·.key == s)).getD 99
  (book.quickest (book.start "scene") [reprStr c] none [.up,.down,.left,.right,.ok,.back,.key "book"]).map fun l => l.length + min i (statements.length-i)).foldl (fun a b => return max (← a) (← b)) (some 0)

/-- Facts that the player also hears. -/
def heard : List Fact := [log,rope,tomasLoft]
/-- What the picture and the words show for each sound. -/
def soundClues : List (Fact × String × String) := [(log,"the kiln window turns dark","[The fire grows quiet]"),(rope,"the boathouse door shakes","[A rope slaps wood]"),(tomasLoft,"dust falls from the loft","[Steps above]")]

/-! ## Staging -/

def box (name : String) (x y z a b c : Float) : Solid := {name, shape := .box ⟨a,b,c⟩, at_ := ⟨x,y,z⟩}
def furniture : List Solid := [box "kiln" 12 14.4 1.2 3 2.6 2.4,box "desk" 1.2 6.4 0.4 1.6 1 0.8,box "table" 11 6.9 0.4 3 1 0.8,box "bench" 2 14 0.45 2.4 1 0.9,box "crates" 22 20 0.6 2 1.4 1.2,box "stove" 22.9 1.2 0.5 1.6 1.6 1]
def stage (held : List Fact) : Blockout := {solids := (house.solidsWith windows held ++ furniture).toArray, runner := {speed := 1.6}}
/-- The place and the size of each thing in meters. -/
def spots : List (Clue Fact) := [⟨key,⟨11.8,6.6,0.85⟩,0.1⟩,⟨soot,⟨4,12,0.4⟩,0.5⟩,⟨cup,⟨2.2,13.4,0.95⟩,0.12⟩,⟨chain,⟨10.2,14.2,1.8⟩,0.4⟩,⟨stain,⟨10.2,14.2,1.4⟩,0.08⟩,⟨ledger,⟨1.4,5.8,0.85⟩,0.35⟩,
  ⟨log,⟨15.6,9.2,1.4⟩,0.4⟩,⟨lampOil,⟨26,14,0.5⟩,0.3⟩,⟨rope,⟨21.6,19.1,1.25⟩,0.5⟩,⟨crumbs,⟨21.8,2.4,0.05⟩,0.3⟩,⟨letter,⟨10,6.6,0.85⟩,0.25⟩,⟨ash,⟨12,12.9,0.3⟩,0.4⟩]
/-- Things that a player on foot cannot see or sees too small. The player starts in the hall. -/
def hidden (g : Blockout) : List (ClueFault Fact) := clueFaults g (((house.rooms.find? (·.place == hall)).map Plan.Room.middle).getD {}) spots

def cast : List (Person × Vec) := [(ines,⟨11,1.6,1.55⟩),(odile,⟨11,4.6,1.6⟩),(bram,⟨8.6,4.4,1.7⟩),(rhea,⟨13.2,4.8,1.6⟩),(tomas,⟨9.6,5.4,1.5⟩)]
def face (p : Person) : Vec := (cast.lookup p).getD {}
def wide : Viewpoint := {at_ := ⟨15.4,0.7,2.1⟩, aim := ⟨10.6,3.9,1.4⟩, tall := 52}
def onOdile : Viewpoint := {at_ := ⟨12.1,1.3,1.6⟩, aim := ⟨11,4.6,1.55⟩, tall := 24}
def onInes : Viewpoint := {at_ := ⟨12.1,5.1,1.6⟩, aim := ⟨11,1.6,1.5⟩, tall := 24}
/-- The shot for each text of the scene. -/
def shotOf (key : String) : Viewpoint := if ["proof","weak","weakCup","weakLog","broken","why"].contains key then onOdile else if ["who","justice","mercy","shame"].contains key then onInes else wide
def filming (shot : String → Viewpoint) : Dialogue.Stage (Node × Mind) Unit Person where
  scene := Scene.blocks (stage [key])
  shot := fun s => shot ((finale true).line s.1).2
  head := fun _ => face
/-- Lines whose speaker is not in the picture, and cuts that swap Ines and Odile, for both choices about the bread. -/
def badLines (shot : String → Viewpoint) : List (List (String × List Viewpoint.Fault)) :=
  [true,false].map fun k => ((filming shot).faults? (finale k) choices 20 reprStr).getD [("",[])]
def badCuts (shot : String → Viewpoint) : List (List (String × String)) :=
  [true,false].map fun k => ((filming shot).jumps? (finale k) choices 20 ines odile).getD [("","")]

/-! ## A lie breaks. Times are ticks, 60 in a second. -/

inductive Cue where | hush | strike | shake | line deriving DecidableEq, Repr
def caught : Timeline Nat Cue := ({segments := [(.hush,12),(.strike,2),(.shake,40)], last := .line} : Sequence Nat Cue).fromTime 0
def when_ (c : Cue) : Nat := ((caught.find? (·.event == c)).map (·.atTime)).getD 9999

/-! ## Save -/

def minds : List Mind := [true,false].flatMap fun a => [[],[bram],[rhea],[rhea,bram],[bram,rhea]].flatMap fun b => ([] :: [Choice.letter,.cup,.log].flatMap fun x => [x] :: ([Choice.letter,.cup,.log].filter (· != x)).map ([·,x])).map fun c => ⟨a,b,c⟩
def nodes : List Node := [.open_,.tomas,.who,.bram,.rhea,.proof,.weak,.weakCup,.weakLog,.broken,.why,.justice,.mercy,.shame]
/-- With `forgets`, the save does not hold the secret. -/
def codec (forgets : Bool := false) : SaveCodec ((Node × Mind) × Unit) (Nat × Nat) where
  encode s := (nodes.idxOf s.1.1,minds.idxOf (if forgets then {s.1.2 with secret := true} else s.1.2))
  decode x := do return ((← nodes[x.1]?,← minds[x.2]?),())

/-! ## Trust of Tomas -/

def trust : Standing Fact := {low := -2, initial := 0, high := 3, rise := 2, fall := 2, weight := fun | .kept => 2 | .told => -2 | .blamedTomas => -1 | _ => 0}

/-! ## Flow of play. Times and strain are estimates of the designer. -/

def flow : Flow := {quiet := 240, push := 900, slack := 10, beats := [
  {name := "Arrival in the rain", seconds := 90, role := .story, strain := 1, story := "Ansel Vell is dead, and the kiln still burns.", art := ["rain","house at night"]},
  {name := "The glaze room", seconds := 150, role := .teach, skill := "search", strain := 2, reward := "gray lips", art := ["glaze room","body under a cloth"]},
  {name := "First statement", seconds := 120, role := .teach, skill := "question", strain := 2, reward := "Odile's words", story := "The sister keeps the books.", art := ["Odile","office"]},
  {name := "Chain and log", seconds := 180, role := .teach, skill := "join", strain := 3, reward := "the hour of the deed", art := ["kiln","damper chain"]},
  {name := "Crumbs", seconds := 200, role := .teach, skill := "expose a lie", strain := 4, reward := "Tomas talks", art := ["kitchen","Tomas"]},
  {name := "Secret of Tomas", seconds := 120, role := .story, strain := 2, reward := "a choice", story := "Tomas feeds two brothers.", art := ["loft"]},
  {name := "Rest of the night", seconds := 230, role := .test, skill := "search", strain := 4, reward := "the ash", art := ["yard","lamp"]},
  {name := "Morning boat", seconds := 90, role := .rest, strain := 1, reward := "a letter", story := "Ansel wrote to the insurer.", art := ["sunrise","boat"]},
  {name := "Boathouse", seconds := 200, role := .test, skill := "expose a lie", strain := 5, reward := "Rhea's real trade", art := ["boathouse","rope"]},
  {name := "Violet ink", seconds := 220, role := .test, skill := "join", strain := 6, reward := "the lie of Odile", art := ["ink","close view of the chain"]},
  {name := "All in the hall", seconds := 230, role := .test, skill := "question", strain := 8, reward := "a confession", art := ["hall","five portraits"]},
  {name := "The report", seconds := 80, role := .story, strain := 2, reward := "one of three endings", story := "The report has nine pages or ten.", art := ["desk","boat horn"]}]}
/-- Seconds until the player has the first reward of a skill. -/
def until_ (skill : String) : Nat := ((flow.beats.takeWhile (·.skill != skill)).map (·.seconds)).sum + (((flow.beats.find? (·.skill == skill)).map (·.seconds)).getD 9999)

/-! ## Broken versions -/

/-- The first draft of the pairs did not accept what Tomas saw through the kitchen window. -/
def firstPairs : List (Fact × Fact × Fact) := accepted.filter (·.2.1 != tomasWindow)
/-- Rhea walks back in no time. -/
def hurried : CaseFile Person Room := {night with night := night.night.map fun s => if s == ⟨rhea,hall,113,150⟩ then {s with from_ := 110} else s}
/-- The camera on Odile stands on the other side of the two speakers. -/
def flipped : Viewpoint := {onOdile with at_ := ⟨9.9,1.3,1.6⟩}
def flippedOf (key : String) : Viewpoint := if shotOf key == onOdile then flipped else shotOf key
def endingsOf (secret : Bool) : List Fact := ((plays secret).map (·.ending)).eraseDups

def short (clues : List Fact) : Bool := let l := (proofs clues).map List.length; !l.isEmpty && l.all fun n => 3 < n && n ≤ 7
/-- Nothing shuts anything. -/
def loose : AreaMap Room Fact := {inquiry with finds := inquiry.finds.map fun f => {f with without := []}}
/-- The searches are slow, so each gets one broken version. -/
def broken : List (String × Bool) := [
  ("No proof needs more than seven clues, and no three clues suffice",short (clues.erase crumbs)),
  ("The player can prove the case",finishes (inquiry.losing [soot]) truthful),
  ("No truth without these things",needed careful letter),
  ("A player who blames nobody wrongly can always reach the truth",noTrap noLetter truthful),
  ("Each position leads to some ending",noTrap (inquiry.losing [shame]) ended),
  ("Without the letter the case was lost with the ash",trap careful truthful),
  ("Each position with a way to the truth has a hint",({inquiry with doors := inquiry.doors.drop 1}).unguided office truthful == some []),
  ("Each ending has a way",endings.all fun e => finishes (inquiry.losing [shame]) {facts := [[e]]}),
  ("One play never has two endings",never loose twice)]

def brief : List (Brief Nat) := [
  ⟨1,"Room plan",[``house,``windows,``furniture,``spots],[
    .sample "The rooms and the furniture have no faults" (house.issues.isEmpty && house.badWindows windows == [] && (stage [key,morning]).issues.isEmpty),
    .sample "The player can stand near each thing and see it in a useful size" (hidden (stage [key,morning]) == [])]⟩,
  ⟨2,"The night",[``night,``deed],[
    .sample "Nobody is in two rooms at once, and each way takes enough time" (night.issues == []),
    .sample "Without time for the way the check finds the fault" (hurried.issues != []),
    .sample "The way between two rooms never takes a person more than five spare minutes" (night.gaps 5 == []),
    .sample "Only the culprit has means, motive and four minutes at the damper" (night.doers suspects deed == [culprit])]⟩,
  ⟨3,"One solution",[``solutions,``fits,``truth,``proofs],[
    .sample "All clues together leave the true solution alone" (left clues == [truth]),
    .sample "Four clues are vital, and nothing in the game takes them away" (vital == [soot,cup,log,crumbs] && lasting vital),
    .sample "The ash can be lost" (!lasting [ash] && trap careful {facts := [[ash]]}),
    .sample "No proof needs more than seven clues, and no three clues suffice" (short clues),
    .sample "The clues free each innocent person" (suspects.all fun p => p.who == culprit || (left clues).all (·.who != p.who))]⟩,
  ⟨4,"Statements",[``statements,``traces,``views],[
    .sample "Each lie hides something, and each true statement tells what the speaker could know" (night.statementFaults statements == []),
    .sample "The walls allow these views between two rooms and no others" (let l := house.views shut (walk := ground); l.all views.contains && views.all l.contains),
    .sample "Nobody can watch the deed" (night.onlookers theDeed == []),
    .sample "With open doors four people could have watched it" (watched.map (·.1) == [ansel,bram,tomas,rhea]),
    .sample "Each trace is true" (traces.all fun t => night.holds t.2)]⟩,
  ⟨5,"Lies",[``accepted,``traces],[
    .sample "The game accepts each real contradiction and no other pair" (pairFaults accepted == []),
    .sample "The first list of pairs missed what Tomas saw" (pairFaults firstPairs == [.refused rheaHall tomasWindow])]⟩,
  ⟨6,"Links and locks",[``inquiry],[
    .sample "Each condition uses a fact that the game can give" inquiry.issues.isEmpty]⟩,
  ⟨7,"Way to the truth",[``careful,``finishes],[
    .sample "The player can prove the case" (finishes inquiry truthful),
    .sample "No truth without these things" ([soot,chain,log,stain,crumbs,ledger].all (needed careful))]⟩,
  ⟨8,"Dead ends",[``careful,``noLetter],[
    .sample "A player who blames nobody wrongly can always reach the truth" (noTrap careful truthful),
    .sample "Each position leads to some ending" (noTrap inquiry ended),
    .sample "Without the letter the case was lost with the ash" (trap noLetter truthful)]⟩,
  ⟨9,"Hints",[``inquiry],[
    .sample "Each position with a way to the truth has a hint" (inquiry.unguided office truthful == some []),
    .review "Read the hints. Check that none of them names the culprit."]⟩,
  ⟨10,"Endings",[``endings,``finale],[
    .sample "Each ending has a way" (endings.all fun e => finishes inquiry {facts := [[e]]}),
    .sample "One play never has two endings" (never inquiry twice),
    .sample "The last scene always ends" ([true,false].all fun k => (finale k).completion choices 20 matches .bounded ..),
    .sample "Random replies in the last scene reach the truth in one of three plays" ([true,false].all fun k => luck k == some (1/3)),
    .sample "The kind ending needs the kept secret" (endingsOf true == [justice,mercy,shame] || (endingsOf true).contains mercy && !(endingsOf false).contains mercy)]⟩,
  ⟨11,"Choices and memory",[``finale,``trust],[
    .sample "The choice about the bread changes at least thirty words" (30 ≤ changed),
    .sample "Two replies lead to the same story only if both are a second wrong proof" ([true,false].all fun k => ((finale k).idleChoices?).any fun l => l.all fun (s,a,b) => s.1.2.tried.length == 1 && a != .stain && b != .stain),
    .sample "Bram never speaks about the bread before he knows" (!leak (finale true)),
    .sample "The first text of Bram gave the secret away" (leak (finale true true)),
    .sample "A kept secret outweighs one accusation" (0 < (trust.settle (trust.settle trust.start [kept]) [blamedTomas]).level)]⟩,
  ⟨12,"Text and length",[``table,``scenes],[
    .sample "Each text exists in both languages" words.issues.isEmpty,
    .sample "Each text of the last scene fits into three lines" ([true,false].all fun k => (finale k).auditText choices textPlan 20 == .unreachable),
    .sample "The last scene takes one to three minutes" (scenes.all fun p => [Lang.en,.de].all fun l => (reading l p) ≤ 180 && 30 ≤ reading l p),
    .sample "One play shows a quarter to two thirds of the words of the scene, and three plays show all" (share.any (fun (a,b) => 1/4 ≤ a && b ≤ 2/3) && (Dialogue.Play.cover (weight .en) scenes).length == 3),
    .sample "A second play can bring two fifths new words after each first play" ((Dialogue.Play.secondPlay? (weight .en) scenes).any fun x => 2/5 ≤ x.1),
    .review "Let a native speaker read all lines aloud. Record lines that sound like another person."]⟩,
  ⟨13,"Notebook",[``book,``style],[
    .sample "The book has no trap and no silent button" (book.faults == []),
    .sample "The farthest pair of statement and thing needs at most ten presses" ((farthest book).any (· ≤ 10)),
    .sample "Without statements on the page of things one contradiction is out of reach" (farthest (book false) == none),
    .sample "The text pages have no faults in both languages" ([Lang.en,.de].all fun l => table.all fun r => ((talkScreen l "Odile Vell" r.1).faults look).isEmpty),
    .sample "Things and statements also differ without color" ((style.confused [("violet","rust")] 8).isEmpty)]⟩,
  ⟨14,"Staging",[``wide,``onOdile,``onInes,``cast],[
    .sample "Each speaker is in the frame of the own line" (badLines shotOf == [[],[]]),
    .sample "No cut swaps the two speakers" (badCuts shotOf == [[],[]]),
    .sample "A camera on the other side would swap them" ((badCuts flippedOf).all (!·.isEmpty)),
    .sample "A face fills at least a seventh of a close picture" (0.143 ≤ onOdile.fills (face odile) 0.25 && 0.143 ≤ onInes.fills (face ines) 0.25)]⟩,
  ⟨15,"Reaction to a broken lie",[``caught],[
    .sample "The sound comes within a quarter second and the next line after less than a second" (when_ .strike ≤ 15 && when_ .strike < when_ .shake && when_ .line ≤ 60),
    .sample "Each sound with a fact has a picture and words" (heard.all fun f => soundClues.any fun (g,p,w) => f == g && p != "" && w != "")]⟩,
  ⟨16,"Save",[``codec],[
    .sample "Each position of the last scene comes back from a save" ([true,false].all fun k => (codec.findLoss (finale k).system (fun _ => true) (Dialogue.Script.inputs choices) 20) == .unreachable),
    .sample "A save without the secret would lose it" ((codec true).findLoss (finale false).system (fun _ => true) (Dialogue.Script.inputs choices) 20 != .unreachable)]⟩,
  ⟨17,"Flow of play",[``flow],[
    .sample "Each beat has a time, a role and a strain" flow.complete,
    .sample "The first thing comes in four minutes and the first broken lie in thirteen" (until_ "search" ≤ 240 && until_ "expose a lie" ≤ 780),
    .sample "The greatest strain comes in the last quarter" ((flow.beats.take (flow.beats.length*3/4)).all (·.strain < 8)),
    .review "Play the first night with a new player. Record what the player believes after each room."]⟩]

/-! ## Aims. No person has played this game yet. -/

def version : String := Brief.version (night.night,statements,flow,table)
def aim (key : Nat) (player : String) (limits : List (String × Brief.Basis)) (gaps : List String := []) : Brief.Aim Nat := ⟨key,player,limits.map fun (l,b) => .limit l b,gaps⟩
def fit : Brief.Basis := .fitted "The limit repeats a result of the check."
def taste : Brief.Basis := .assumed "The designer chose the number."
def aims : List (Brief.Aim Nat) := [
  aim 1 "Finds each thing by looking and not by clicking on every wall." [("The player can stand near each thing and see it in a useful size",taste)],
  aim 2 "Can draw the night as a table and finds no hole." [("Only the culprit has means, motive and four minutes at the damper",.derived [``night] "The damper must be shut long enough.")],
  aim 3 "Is sure of the culprit and can say why." [("All clues together leave the true solution alone",.derived [``solutions] "A fair case has one solution."),("No proof needs more than seven clues, and no three clues suffice",fit)] ["The game asks for the chain and the ledger, but no smallest proof needs them. A player can be sure before the game agrees."],
  aim 4 "Understands why an innocent person lies." [],
  aim 5 "Feels clever when a lie breaks." [("The game accepts each real contradiction and no other pair",.derived [``night] "A right thought must never count as wrong.")],
  aim 6 "Goes where the curiosity leads." [],
  aim 7 "Works for the proof." [],
  aim 8 "Plays without fear of a lost case." [("A player who blames nobody wrongly can always reach the truth",.derived [``inquiry] "Missing one thing must not end the case.")],
  aim 9 "Gets help without the answer." [],
  aim 10 "Reads the ending as an answer to the own choice." [("Random replies in the last scene reach the truth in one of three plays",fit)] ["A guess still reaches the truth in one of three plays of the last scene."],
  aim 11 "Notices that people remember." [("The choice about the bread changes at least thirty words",taste)],
  aim 12 "Reads on because the lines are short." [("The last scene takes one to three minutes",taste),("One play shows a quarter to two thirds of the words of the scene, and three plays show all",fit)] ["The table holds the last scene and the clues only, not the whole script."],
  aim 13 "Thinks about the case and not about the book." [("The farthest pair of statement and thing needs at most ten presses",taste),("Things and statements also differ without color",fit)],
  aim 14 "Always knows who speaks and who listens." [("A face fills at least a seventh of a close picture",taste)] ["Nobody walks in this scene, so the check covers no entrance."],
  aim 15 "Feels the moment in which the lie breaks." [("The sound comes within a quarter second and the next line after less than a second",taste)],
  aim 16 "Stops at any line and goes on later." [],
  aim 17 "Wants to know one more thing at each moment." [("The first thing comes in four minutes and the first broken lie in thirteen",taste)] flow.gaps]

run_cmd do
  let rows := brief
  guardBrief (List.range' 1 17) rows
  guardBriefSamples rows ``brief (broken := broken) (tools := [``noTrap,``trap,``never,``finishes,``pairFaults,``hidden])
  guardBriefMap rows (Brief.MapTopic.rooms ++ Brief.MapTopic.direction ++ Brief.InterfaceTopic.talk ++ Brief.MysteryTopic.inquiry ++ Brief.MysteryTopic.branches ++ Brief.MysteryTopic.places) [("Room plan",[1]),("Links and locks",[6]),("Complete route",[7]),("Dead ends",[8]),
    ("Clues before puzzles",[7]),("Endings",[10]),("Flow of play",[17]),("Dialogue and text speed",[12]),
    ("Timetable of the truth",[2]),("Opportunity",[2]),("Statements",[4]),("Accepted contradictions",[5]),("One solution",[3]),("Smallest proofs",[3]),("Hints",[9]),("Guessing",[10]),
    ("Every ending",[10]),("Choices that count",[11]),("Knowledge of the speakers",[11]),("Reading time",[12]),("Second play",[12]),("Save in a talk",[16]),
    ("Clues in view",[1]),("Views between rooms",[4]),("Shots",[14])]
  guardBriefFlow aims 17 flow
  guardBriefAims rows aims version (admitted := List.range' 1 17)
end GamelibTest.ColdKiln
