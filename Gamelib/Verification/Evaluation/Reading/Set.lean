import Gamelib.Verification.Evaluation.Reading.Theme

/-! Scenes for readers, as data. A reader compares two versions of a scene in both orders. Some versions are planted: the author made them worse on purpose. A reader who does not find them does not
judge the other versions.

`Set.pairs` and `Set.marks` make the questions. Each question holds only the lines that a reader needs, so a brief stays at home. This module sends nothing. -/

namespace Gamelib.Evaluation.Reading

/-- Another version of a scene. `note` stays at home. For a planted version it tells what the author spoiled. -/
structure Version where
  name : String
  text : String
  note : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- One scene for one theme. `context` tells who speaks and what happened before. `facts` are true in the story, and a reader sees them. -/
structure Item where
  key : String
  theme : Theme
  context : String := ""
  facts : List String := []
  text : String
  /-- Planted worse versions. -/
  plants : List Version := []
  /-- Other drafts. Nobody knows which one is better. -/
  rivals : List Version := []
  deriving Repr, DecidableEq, Inhabited

structure Set where
  items : List Item
  deriving Repr, DecidableEq, Inhabited

/-- Two ways to ask. A pair is more reliable than a mark, because a reader compares two texts and not a text with an unknown scale. -/
inductive Mode where
  | pairs | marks
  deriving Repr, DecidableEq, Inhabited

/-- One question. Only `passage` and the question and the choices of `criterion` go to a reader. All other fields stay at home. -/
structure Ask where
  item : String
  theme : String
  /-- The other version in a pair, or the version that gets a mark. In a mark, an empty name means the text itself. -/
  version : String
  planted : Bool
  /-- The other version stands first. -/
  swapped : Bool := false
  /-- The text itself, and the other version. In a mark only the first one counts. -/
  text : String
  other : String := ""
  passage : String
  criterion : Criterion
  deriving Repr, DecidableEq

/-- The same lines in the reverse order. The length is the same, so a reader who likes long texts finds no sign. It spoils the order of a threat, a joke or an argument. Write a second planted
version by hand. -/
def backwards (text : String) (note : String := "The lines stand in the reverse order.") : Version := ⟨"backwards","\n".intercalate (text.splitOn "\n").reverse,note⟩

namespace Item
variable (x : Item)
def head : String := "\n".intercalate ((if isBlank x.context then [] else [s!"What a reader knows: {x.context}"]) ++ (if x.facts.isEmpty then [] else [s!"Facts of the story: {" \
  ".intercalate x.facts}"]))
private def join (l : List String) : String := "\n".intercalate (l.filter (!·.isEmpty))

/-- The question about two versions. -/
def pairAsk (v : Version) (planted swapped : Bool) : Ask :=
  let (a,b) := if swapped then (v.text,x.text) else (x.text,v.text)
  { item := x.key, theme := x.theme.name, version := v.name, planted, swapped, text := x.text, other := v.text
    passage := join [x.head,"=== VERSION A ===",a,"=== VERSION B ===",b,"=== END ==="]
    criterion := ⟨"",x.theme.pair ++ " Judge only this quality. The length of a version, its place and its spelling do not count. " ++
      "Answer A or B, and answer same only if you see no difference. Quote a short passage of the version that you choose, without its heading, that shows the difference. For same, quote either \
        version.",["A","B","same"],["A"]⟩ }
/-- The question about one version. -/
def markAsk (v : Version) (planted : Bool) : Ask :=
  { item := x.key, theme := x.theme.name, version := v.name, planted, text := v.text
    passage := join [x.head,"=== TEXT ===",v.text,"=== END ==="]
    criterion := ⟨"",x.theme.question ++ " Give your own answer as one reader. Do not guess what other people feel. Quote a short passage of the text that decided your answer.",x.theme.choices,
      x.theme.choices.take x.theme.enough⟩ }
def asks : Mode → List Ask
  | .pairs => ((x.plants.map (·,true)) ++ x.rivals.map (·,false)).flatMap fun (v,p) => [x.pairAsk v p false,x.pairAsk v p true]
  | .marks => x.markAsk ⟨"",x.text,""⟩ false :: ((x.plants.map (·,true)) ++ x.rivals.map (·,false)).map fun (v,p) => x.markAsk v p
/-- A mark of all texts that a reader gets for this scene. Each change gives another mark, so old opinions expire. -/
def mark (mode : Mode) : String := toString (hash ("\n".intercalate ((x.asks mode).map fun a => a.passage ++ "\n" ++ a.criterion.question ++ "\n" ++ "|".intercalate a.criterion.choices)))
end Item

/-- A reason why the answers to a set would say little. -/
inductive Issue where
  | empty
  | blank (item : String)
  | repeated (word : String)
  /-- The theme needs a name, a question for each mode, different choices, and a wish that not all choices meet. -/
  | badTheme (theme : String)
  /-- Two versions are equal, or a planted version has no note. -/
  | badVersion (item version : String)
  /-- Fewer planted versions for a theme than the caller wants. -/
  | fewPlants (theme : String) (count : Nat)
  /-- A reader who always takes the longer version, or always the shorter one, finds all planted versions of this theme. -/
  | lengthTells (theme : String)
  /-- The text holds a heading of the questions. -/
  | heading (item : String)
  /-- A question about lies without a fact. -/
  | noFacts (item : String)
  deriving Repr, DecidableEq, Inhabited

namespace Set
variable (s : Set)

def themes : List Theme := (s.items.map (·.theme)).eraseDups
/-- The questions with their keys. The order follows only the texts, so the place of a question does not show a planted version. -/
def asks (mode : Mode) : List Ask :=
  ((s.items.flatMap (·.asks mode)).mergeSort fun a b => hash a.passage ≤ hash b.passage).mapIdx fun i a => {a with criterion := {a.criterion with key := s!"q{i+1}"}}
/-- Planted versions of a theme as pairs of the text and the worse version. -/
def planted (theme : String) : List (String × String) := (s.items.filter (·.theme.name == theme)).flatMap fun x => x.plants.map fun p => (x.text,p.text)

/-- All mistakes of a set. `plants` is the least number of planted versions for each theme. -/
def issues (plants : Nat := 2) : List Issue := Id.run do
  if s.items.isEmpty then return [.empty]
  let mut out := #[]
  let keys := s.items.map (·.key)
  for k in keys.eraseDups do if 1 < keys.count k then out := out.push (.repeated k)
  for t in s.themes do
    if isBlank t.name || isBlank t.question || isBlank t.pair || t.enough == 0 || t.choices.length ≤ t.enough || t.choices.any isBlank || t.choices.eraseDups.length != t.choices.length ||
      1 < s.themes.countP (·.name == t.name) then out := out.push (.badTheme t.name)
    let l := s.planted t.name
    if l.length < plants then out := out.push (.fewPlants t.name l.length)
    if !l.isEmpty && (l.all (fun (a,b) => b.length < a.length) || l.all fun (a,b) => a.length < b.length) then out := out.push (.lengthTells t.name)
  for x in s.items do
    let versions := x.plants ++ x.rivals
    if isBlank x.key || isBlank x.text || versions.any (fun v => isBlank v.text || isBlank v.name) then out := out.push (.blank x.key)
    if (x.context :: x.text :: x.facts ++ versions.map (·.text)).any (·.contains "===") then out := out.push (.heading x.key)
    if x.theme.name == "lies" && x.facts.all isBlank then out := out.push (.noFacts x.key)
    let texts := (x.text :: versions.map (·.text)).map (·.trimAscii.toString)
    for v in versions do
      if 1 < texts.count v.text.trimAscii.toString || 1 < versions.countP (·.name == v.name) then out := out.push (.badVersion x.key v.name)
    for v in x.plants do if isBlank v.note then out := out.push (.badVersion x.key v.name)
  return out.toList

/-- The number of questions for one reader and one round. -/
def size (mode : Mode) : Nat := (s.asks mode).length
/-- The bytes of all passages, questions and choices for one reader and one round. A tool adds its own instructions. -/
def bytes (mode : Mode) : Nat := ((s.asks mode).map fun a => a.passage.utf8ByteSize+a.criterion.question.utf8ByteSize+(a.criterion.choices.map (·.utf8ByteSize)).sum).sum

end Set
end Gamelib.Evaluation.Reading
