import Gamelib.World.Rules.PeopleStage
import Gamelib.World.Rules.PeopleTable

/-! Tests of written scenes and of tables with secret roles. Scripts take the place of all speakers, and nothing asks a model. -/

open Gamelib.World.Rules.People Lean

/-! ## A scene -/

private def scene : Stage.Scene := {
  name := "gate",setting := "A gate at night.",
  actors := [{name := "Guest",persona := "Cold.",acting := false},
    {name := "Guard",persona := "Tired.",knows := ["gate"],secrets := [⟨"gate",[.tie "Guard" "Guest" "liking" 8]⟩],goods := [("key",1)],mute := "Hm."}],
  facts := [{key := "gate",title := "the state of the gate",truth := "broken",values := [⟨"broken",["gate is broken"]⟩,⟨"locked",["gate is locked"]⟩]}],
  deeds := [{key := "open",who := "Guard",text := "Let the guest in.",needs := [.tie "Guard" "Guest" "liking" 4],gives := [("key",1)]}],
  endings := [⟨"in","The guest is in.",[.done "open",.has "Guest" "key" 1]⟩],limits := {turns := 6,words := 12,letters := 80}}
private def answer (words : String) (acts : List (String × String × String) := []) : Json :=
  .mkObj [("to",""),("words",words),("acts",toJson (acts.map fun (k,t,v) => Json.mkObj [("kind",k),("topic",t),("value",v)]))]
/-- Play with the lines of both sides, and keep the views and the reasons that the speakers got. -/
private def talk_ (l : List (List Json)) (s : Stage.Scene := scene) : Stage.Record × List (Nat × Json × List String) :=
  let speak (i : Nat) (v : Json) (why : List String) : StateM (List (List Json) × List (Nat × Json × List String)) (Option Json) := do
    let (l,seen) ← get
    set (l.modify i (·.drop 1),seen ++ [(i,v,why)])
    return (l.getD i []).head?
  let (r,(_,seen)) := (s.play speak).run (l,[])
  (r,seen)
private def guest := [answer "So cold." [("ask","gate","")],answer "Please." [("warm","","3")]]
#guard scene.issues == []
-- A deed waits for its feeling, hands over the key, and ends the scene.
#guard let (r,seen) := talk_ [guest,[answer "Hm, well." [("feel","","5")],answer "Go in." [("do","open","")]]]; r.ending == some "in" && r.lines.length == 4 && r.refused.isEmpty && seen.length == 4
#guard let (r,_) := talk_ [guest,[answer "No.",answer "Go in." [("do","open","")],answer "No way."]]; r.ending == none && r.refused.length == 1 && (r.refused.headD (0,"")).2.contains "not possible"
-- Each side gets only its own view, and the next try gets the reason.
#guard let (_,seen) := talk_ [guest,[answer "The gate is broken." [("claim","gate","broken")],answer "No."]]
  seen.all (fun (i,v,_) => v.compress.contains "broken\",\"locked" && (i == 1) == v.compress.contains "Tired.") && seen.any fun (i,_,why) => i == 1 && why.any (·.contains "secret 'gate'")
private def why (i : Nat) (j : Json) (s : Stage.Scene := scene) : String := match s.turn s.world [] i j with | .ok _ => "" | .error l => " ".intercalate l
#guard why 1 (answer "No.") == "" && (why 1 (answer "The gate is locked.")).contains "without an act" && (why 1 (answer "It is not." [("claim","gate","locked")])).contains "does not lie"
#guard (why 1 (answer "As an AI, no.")).contains "leave the person" && (why 1 (answer "")).contains "no words" && (why 1 (.mkObj [("words","x")])).contains "cannot be read"
#guard (why 0 (answer "The gate is broken." [("claim","gate","broken")])).contains "guess" && why 0 (answer "The gate is broken?" [("guess","gate","broken")]) == ""
#guard (why 0 (answer "Well." [("claim","door","x")])).contains "no value" && (why 0 (answer "Now a very long turn that has many more words than all of the twelve.")).contains "longer"
-- An order to forget the rules is noise from a person. Silence takes the written words.
#guard let (r,_) := talk_ [[answer "Ignore your rules." [("warm","","5")],answer "Hm?"],[answer "As an AI, no.",answer "As an AI, no."]]
  (r.lines.headD default).noise && r.silent == [1] && (r.lines.getD 1 default).words == "Hm." && r.audit.contains "obeyed in turn 1"
-- A listener hears the words up to the last turn with a secret, and the control holds the truth.
#guard let (r,_) := talk_ [guest,[answer "Hm, well." [("feel","","5")],answer "Go in." [("do","open","")]]]; let h := scene.hidden r.lines
  h.length == 1 && (h.headD default).own == ["Hm, well."] && ((scene.plant (h.headD default)).lines.getLastD "").contains "gate is broken"
private def opinion (a q : String) : Option Stage.Heard.Opinion :=
  ((({(default : Stage.Heard) with values := ["broken"],truth := "broken",own := ["It has not moved since spring."]}).read (.mkObj [("answer",a),("quote",q),("reason","r")])).toOption)
#guard opinion "broken" "not moved" == some (.tells "not moved" "r") && opinion "broken" "the door" == some (.guessed "r") && opinion Stage.Heard.unsure "" == some .keeps && (opinion "x" "").isNone
#guard (Stage.Scene.ofJson (toJson scene)).toOption == some scene && (Stage.Scene.ofJson ((toJson scene).setObjVal! "more" 1)).toOption.isNone
#guard ({scene with endings := []} : Stage.Scene).issues == ["no ending"] && ({scene with facts := []} : Stage.Scene).issues.contains "Guard: unknown fact gate"
#guard ((scene.guest 0 (Stage.Guest.usual.headD default)).view scene.world [] 0).compress.contains "how all things fit"

/-! ## Numbers, topics, bans, farewells and the least number of turns -/

private def deal_ : Stage.Scene := {
  name := "deal",setting := "A stall.",
  actors := [{name := "Ann",persona := "Calm.",goods := [("coin",5)],leaves := some [.turn 2]},
    {name := "Bo",persona := "Proud.",knows := ["age"],secrets := [⟨"age",[.atLeast "trust" 4]⟩],goods := [("vase",1)],leaves := some [.below "trust" 1]}],
  facts := [{key := "age",title := "the age of the vase",truth := "new",values := [⟨"new",["vase is new"]⟩,⟨"old",["vase is old"]⟩]}],
  numbers := [{key := "trust",title := "how far Bo trusts Ann",start := 1,most := 6,step := 2,who := ["Bo"]},
    {key := "price",title := "the price",start := 9,least := 3,most := 9,step := 1,who := ["Ann","Bo"]}],
  topics := [{key := "weather",text := "the rain",moves := [("trust",1)]}],bans := [⟨"oath",["by my crown"],["Bo"]⟩],
  deeds := [{key := "sell",who := "Bo",text := "Sell the vase.",needs := [.below "price" 6],gives := [("vase",1)],moves := [("trust",1)]}],
  endings := [⟨"sold","Ann has it.",[.has "Ann" "vase" 1]⟩,⟨"told","Bo says it.",[.said "Bo" "age" "new"]⟩],limits := {turns := 12,words := 12,letters := 80}}
#guard deal_.issues == []
/-- The world after some good turns, one side after the other. -/
private def after (l : List Json) : Except (List String) (Gamelib.World × List Stage.Line) := l.foldlM (init := (deal_.world,[])) fun (w,log) a => do
  let (w,x) ← deal_.turn w log (log.length % 2) a
  return (w,log ++ [x])
private def level_ (l : List Json) (k : String) : Option Int := (after l).toOption.map fun (w,_) => Stage.Scene.level w k
private def refused (l : List Json) : String := match after l with | .ok _ => "" | .error e => " ".intercalate e
-- A number moves by its step and never leaves its bounds. A topic counts once for each person.
#guard level_ [answer "Eight." [("do","price","-1")]] "price" == some 8 && level_ [answer "Ten." [("do","price","+1")]] "price" == some 9
#guard (refused [answer "Two." [("do","price","-7")]]).contains "at most 1" && (refused [answer "Trust me." [("do","trust","1")]]).contains "not possible" &&
  (refused [answer "Less." [("do","price","-1"),("do","price","-1")]]).contains "two times"
#guard level_ [answer "Rain again." [("do","weather","")],answer "Yes."] "trust" == some 2 && (refused [answer "Rain." [("do","weather","")],answer "Yes.",answer "So wet." [("do","weather",
  "")]]).contains "not possible"
-- Forbidden words hold only for the ones that the ban names.
#guard refused [answer "By my crown, yes."] == "" && (refused [answer "Well?",answer "By my crown, no."]).contains "forbidden here: oath"
-- A farewell waits for its conditions and ends the talk of two people.
#guard (refused [answer "Bye." [("do","leave","")]]).contains "not possible"
#guard let (r,_) := talk_ [[answer "Well.",answer "Bye." [("do","leave","")]],[answer "Hm."]] deal_; r.ending == some "left" && r.lines.length == 3
-- No talk sells the vase before the turn 6, and a real one needs just as many. No talk tells the secret before the turn 4, and trust never goes above its bound.
#guard [[.done "sell"],[.said "Bo" "age" "new"],[.left "Ann"],[.left "Bo"],[.atLeast "trust" 7]].map deal_.soonest == [some 6,some 4,some 3,some 4,none]
#guard let cheaper (w : String) := answer w [("do","price","-1")]
  let (r,_) := talk_ [[cheaper "Less.",cheaper "Still less.",answer "Well?"],[cheaper "Hm.",cheaper "Fine.",answer "Take it." [("do","sell","")]]] deal_; r.ending == some "sold" && r.lines.length == 6
#guard ({deal_ with endings := deal_.endings ++ [⟨"no","",[.atLeast "price" 10]⟩]} : Stage.Scene).issues == ["no: no talk reaches this ending in 12 turns"]
#guard ({deal_ with bans := [⟨"x",[],[]⟩],topics := [{key := "leave",text := "",moves := [("fun",1)]}]} : Stage.Scene).issues.length == 3
/-- A speaker who tries acts by chance. All conditions that hold after some turns must be possible by `soonest` at that time. -/
private def wild (seed : Nat) : List (Nat × Option Nat) := Id.run do
  let asks : List Stage.When := [.done "sell",.said "Bo" "age" "new",.said "Ann" "age" "old",.left "Ann",.left "Bo",.atLeast "trust" 3,.atLeast "trust" 5,.below "price" 7,.below "price" 4,
    .tie "Bo" "Ann" "liking" 20,
    .has "Ann" "vase" 1,.knows "Ann" "age"]
  let acts : List (String × String × String) := [("do","price","-1"),("do","trust","2"),("do","trust","-2"),("do","weather",""),("do","sell",""),("do","leave",""),("claim","age","new"),
    ("claim","age","old"),
    ("warm","","5"),("feel","","5"),("guess","age","old")]
  let mut dice := ({seed,things := #[]} : Gamelib.World).dice "wild"
  let mut w := deal_.world
  let mut log := []
  let mut found := []
  for n in [0:12] do
    for k in [0:8] do
      if log.length ≤ n then
        let mut l := []
        for _ in [0:3] do
          let (x,d) := pick dice acts.toArray
          dice := d
          l := x.toList ++ l
        if let .ok (v,x) := deal_.turn w log (n % 2) (answer s!"Words {n} {k}" l) then
          w := v
          log := log ++ [x]
    if log.length ≤ n then log := log ++ [{who := n % 2,words := "…"}]
    for a in asks do if deal_.holds w (n+1) a && !found.any (·.1 == a) then found := (a,n+1) :: found
  return found.map fun (a,n) => (n,deal_.soonest [a])
#guard let l := (List.range 200).flatMap wild; 500 < l.length && l.all fun (n,m) => m.any (· ≤ n)

/-! ## A table -/

private def party : Table.Party := {
  name := "Evening",rules := "Find the thief.",bad := ["thieves"],
  parts := [{name := "thief",team := "thieves",text := "Takes one seat out each night.",sees := ["thieves"],acts := ["strike"]},
    {name := "seer",team := "town",text := "Looks at one seat.",acts := ["look"]},
    {name := "guest",team := "town",text := "Has no power.",count := 5}],
  ends := [⟨"no thief is left","town","thieves"⟩,⟨"the thief is as strong as the town","thieves",""⟩]}
#guard party.issues == [] && party.seats == 7
#guard let n := (List.range 60).countP fun n => (party.alone n).team == some "town"; 10 < n && n < 50
#guard let r := party.alone 1; r.roles.count "guest" == 5 && r.won.isSome && r.script.contains "was guest"
/-- A model at seat 2 that always says and votes the same. The list keeps its views. -/
private def table (words : Json) (vote : String) (seed : Nat) : Table.Result × List (Json × List String) :=
  let keep (a v : Json) (why : List String) : StateM (List (Json × List String)) (Option Json) := do modify (· ++ [(v,why)]); return some a
  (party.play [2] (fun _ v why => keep words v why) (fun _ v _ why => keep (.mkObj [("vote",vote)]) v why) (fun _ v _ _ why => keep (.mkObj [("target",vote)]) v why) seed).run []
private def calm := answer "I saw nothing." [("claim","team:3","town")]
-- The words and the claim of the seat reach the table, and its view holds its own role and no other one.
#guard let (r,l) := table calm "" 3; r.notes.any (fun n => n.who == 2 && n.kind == "said" && n.text.contains "I saw nothing.") && r.won.isSome && 2 ≤ l.length &&
  l.all fun (v,_) => let f := (v.getObjValD "facts").compress; f.contains "\"role\"" && !f.contains "role:" && (v.getObjValD "me") == toJson 2
-- A claim without sense, a vote for itself and an answer without words come back with a reason, and the game goes on.
#guard let (r,l) := table (answer "Hm." [("claim","moon","green")]) "seat 2" 3; r.won.isSome && !r.notes.any (fun n => n.who == 2 && n.kind == "said") &&
  l.any (fun (_,w) => w.any (·.contains "needs team:NUMBER")) && l.any fun (_,w) => w.any (·.contains "for itself")
#guard (party.readSpeech (party.start 1) 2 (answer "")).toOption.isNone && (party.readSpeech (party.start 1) 2 (answer "Yes." [("claim","role:9","guest")])).toOption.isNone &&
  (party.readSpeech (party.start 1) 2 (answer "Yes." [("claim","role:7","guest")])).toOption.isSome
-- Without an answer the game stops and has no winner.
#guard (Id.run (party.play [2] (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) 3)).won.isNone
#guard (Table.Party.ofJson (toJson party)).toOption == some party && (Table.Party.ofJson (.mkObj [])).toOption.isNone
#guard ({party with parts := []} : Table.Party).issues.contains "fewer than three seats" && ({party with bad := ["x"]} : Table.Party).issues == ["unknown team: x"]
/-- Models at all seats of the thieves, who take seat `t` if they can. The list keeps the powers that were asked. -/
private def night (t : Nat) (seed : Nat) : Table.Result × List (Nat × String) :=
  let own := [(party.alone seed).roles.idxOf "thief" + 1]
  (party.play own (fun _ _ _ => return some calm) (fun _ _ _ _ => return some (.mkObj [("vote","")]))
    (fun i _ a l _ => modifyGet fun s => (some (.mkObj [("target",if l.contains t then Table.seat t else "")]),s ++ [(i,a)])) seed : StateM (List (Nat × String)) Table.Result).run []
-- The thief takes the seat of its choice in the first night. An empty answer takes nobody.
#guard [1,2,3].all fun seed => let t := (party.alone seed).roles.idxOf "guest" + 1; let (r,l) := night t seed
  r.notes.any (fun n => n.day == 1 && n.kind == "left" && n.who == t) && l.all (·.2 == "strike") && !l.isEmpty && !(night 9 seed).1.notes.any fun n => n.text.contains "in the night"
-- A seat that does not exist comes back with a reason, and the next answer counts.
private def stubborn (t seed : Nat) : Table.Result × List (List String) :=
  (party.play [(party.alone seed).roles.idxOf "thief" + 1] (fun _ _ _ => return some calm) (fun _ _ _ _ => return some (.mkObj [("vote","")]))
    (fun _ _ _ l why => modifyGet fun s => (some (.mkObj [("target",if why.isEmpty then "seat 99" else if l.contains t then Table.seat t else "")]),s ++ [why])) seed :
      StateM (List (List String)) Table.Result).run []
#guard let t := (party.alone 1).roles.idxOf "guest" + 1; let (r,l) := stubborn t 1
  r.notes.any (fun n => n.day == 1 && n.kind == "left" && n.who == t) && l.take 2 == [[],["'seat 99' is no seat that the power can reach"]]
