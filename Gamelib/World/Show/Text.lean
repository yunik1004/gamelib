import Gamelib.Presentation.Localization

/-! The texts of a game in several languages. A text has a key and slots such as `{name}`, and each language has its own order of words. `Presentation.Localization` finds missing texts and wrong
slots. This module adds forms for numbers and Korean particles, and reads the tables from plain strings.

A key such as `coins#one` is the form `one` of `coins`. The form of a number depends on the language: see `form`. A text for Korean can hold a pair such as `{name}(은/는)`. The last letter before it
decides.

Limits: the rules for whole numbers of a few languages, no cases and no genders. -/

namespace Gamelib.World.Show

/-- The form of a whole number in a language, with the names of CLDR. The language is the part before a hyphen. Unknown languages have the forms of English. -/
def form (locale : String) (n : Nat) : String :=
  let l := ((locale.splitOn "-").head?).getD ""
  if ["ko","ja","zh","vi","th","id"].contains l then "other"
  else if ["ru","uk"].contains l then
    if n%10 == 1 && n%100 != 11 then "one" else if 2 ≤ n%10 && n%10 ≤ 4 && !(12 ≤ n%100 && n%100 ≤ 14) then "few" else "many"
  else if l == "pl" then if n == 1 then "one" else if 2 ≤ n%10 && n%10 ≤ 4 && !(12 ≤ n%100 && n%100 ≤ 14) then "few" else "many"
  else if l == "cs" || l == "sk" then if n == 1 then "one" else if 2 ≤ n && n ≤ 4 then "few" else "other"
  else if l == "fr" || l == "pt" then if n ≤ 1 then "one" else "other"
  else if n == 1 then "one" else "other"

/-- The forms that whole numbers use in a language. -/
def forms (locale : String) : List String := ((List.range 120).map (form locale)).eraseDups

/-- Choose the Korean particle for each pair in the text, such as `(은/는)`. The first one follows a final consonant. Before `로`, the consonant `ㄹ` counts as none. Other text in brackets stays. -/
def particles (s : String) : String :=
  let pairs := [("은","는"),("이","가"),("을","를"),("과","와"),("으로","로"),("아","야"),("이라","라")]
  let fix (s : String) (pair : String × String) : String :=
    let (a,b) := pair
    match s.splitOn s!"({a}/{b})" with
    | [] => s
    | first :: rest => rest.foldl (init := first) fun out next =>
      let last := (out.toList.getLast?.map (·.toNat)).getD 0
      let final := if 0xac00 ≤ last && last ≤ 0xd7a3 then (last - 0xac00) % 28
          else if [0x30,0x31,0x33,0x36,0x37,0x38].contains last then (if last == 0x31 || last == 0x37 || last == 0x38 then 8 else 1) else 0
      out ++ (if final == 0 || b == "로" && final == 8 then b else a) ++ next
  pairs.foldl fix s

/-- Cut a text with slots such as `{name}` into its parts. A bracket without an end stays as text. -/
def template (s : String) : List (TextPart String) :=
  match s.splitOn "{" with
  | [] => []
  | first :: rest => (TextPart.literal first :: rest.flatMap fun t => match t.splitOn "}" with
      | name :: x :: l => [.slot name,.literal ("}".intercalate (x :: l))]
      | _ => [.literal ("{" ++ t)]).filter (· != .literal "")

/-- All texts of a game with their index. -/
structure Texts where
  table : Localization String String String
  index : Localizer String String String

private def plural? (key : String) : Option (String × String) := match key.splitOn "#" with | [a,b] => some (a,b) | _ => none

/-- Read the tables: for each language its keys and texts. A form that a language does not use needs no text. -/
def Texts.read (tables : List (String × List (String × String))) : Texts :=
  let locales := tables.map (·.1)
  let bases := ((tables.flatMap (·.2)).filterMap fun (k,_) => (plural? k).map (·.1)).eraseDups
  let all := (locales.flatMap forms).eraseDups
  let keys := (((tables.flatMap (·.2)).map (·.1)).filter fun k => (plural? k).isNone) ++ bases.flatMap fun b => all.map (b ++ "#" ++ ·)
  let keys := keys.eraseDups
  let entries := tables.flatMap fun (l,t) => (t.map fun (k,s) => ((l,k),template s)) ++ bases.flatMap fun b => all.filterMap fun f =>
    if (forms l).contains f || (t.lookup (b ++ "#" ++ f)).isSome then none else
      (t.find? fun (k,_) => (plural? k).any (·.1 == b)).map fun (_,s) => ((l,b ++ "#" ++ f),template s)
  let slots (k : String) : List String :=
    let base := (plural? k).map (·.1)
    ((entries.find? fun ((_,j),_) => j == k || base.isSome && (plural? j).map (·.1) == base).map fun (_,p) => TextPart.slots p).getD []
  let table : Localization String String String := {locales,keys,parameters := slots,entries}
  ⟨table,table.prepare⟩

/-- Missing texts, unknown keys, and texts whose slots differ between languages. -/
def Texts.issues (t : Texts) : List (TranslationIssue String String String) := t.table.issues.filter fun
  -- A form that the language does not use.
  | .entry l k .missing => (plural? k).all fun (_,f) => (forms l).contains f
  | _ => true

/-- The text for a key. `count` chooses the form of a number and fills the slot `count`. A missing text gives the key in brackets, so that it is easy to see. -/
def Texts.say (t : Texts) (locale key : String) (values : List (String × String) := []) (count : Option Nat := none) : String :=
  let values := match count with | some n => ("count",toString n) :: values | none => values
  let key' := match count with | some n => if t.table.keys.contains s!"{key}#{form locale n}" then s!"{key}#{form locale n}" else key | none => key
  match t.index.substitute locale key' (values.lookup ·) with
  | .ok s => if locale.startsWith "ko" then particles s else s
  | .error _ => s!"[{key}]"

end Gamelib.World.Show
