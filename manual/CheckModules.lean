import CheckImports
import Lean
import Gamelib

private def cells (line : String) : List String :=
  let line := (line.replace "\\|" "∣").trimAscii
  let body := (line.dropPrefix "|").dropSuffix "|"
  body.toString.splitOn "|" |>.map fun s => s.trimAscii.toString

private def separator (columns : List String) : Bool :=
  columns.length == 2 && columns.all fun column =>
    let rule := (column.dropPrefix ":").dropSuffix ":"
    !rule.isEmpty && rule.toString.toList.all (· == '-')

#guard separator (cells "| :---- | ----: |")
#guard !separator (cells "| :--- | content |")

private def indexEntry (area : Option String) (columns : List String) : Option String := do
  let [link, description] := columns | none
  guard (!description.isEmpty)
  let [label, target] := link.splitOn "](" | none
  let name := (← label.dropPrefix? "[").toString
  guard (!name.contains '/' && (name.splitOn ".").all fun part => !part.isEmpty)
  let suffix := match area with
    | some a => if name == a then name else s!"{a}.{name}"
    | none => name
  let path := suffix.replace "." "/" ++ ".lean"
  let basePath := if area.isSome then "../Gamelib/" else ""
  guard (target == s!"{basePath}{path})")
  return path

private def indexRow (area : Option String) (line : String) : Option String :=
  indexEntry area (cells line)

#guard indexRow (some "Time") "| [Runs.Basic](../Gamelib/Time/Runs/Basic.lean) | Windows |" ==
  some "Time/Runs/Basic.lean"
#guard indexRow (some "Time") "| [Runs](../Gamelib/Time/Runs/Basic.lean) | Windows |" == none
#guard indexRow none "| [Rhythm.Cues](Rhythm/Cues.lean) | Chart cues |" == some "Rhythm/Cues.lean"
#guard indexRow none "| [Cues](Rhythm/Cues.lean) | Chart cues |" == none

#guard indexRow (some "Time") "|[Time](../Gamelib/Time.lean)| [See](guide) |" == some "Time.lean"
#guard indexRow none "| [A](A.lean) | |" == none
#guard indexRow none "| [A](A.lean) | Coverage | [A](A.lean) |" == none
#guard indexRow none "| [Rhythm/Cues](Rhythm/Cues.lean) | Coverage |" == none

private def fenceStart (line : String) : Option (Char × Nat) := do
  let marker ← line.front?
  guard (marker == '`' || marker == '~')
  let length := (line.takeWhile marker).positions.length
  guard (length ≥ 3)
  return (marker, length)

private def parseIndex (guide heading ending : String) (modules : Bool) (lines : List String) :
    Except String (Std.HashMap String String) := do
  let header := if modules then ["Module", "Features"] else ["Test module", "Coverage"]
  let mut active := false
  let mut found := false
  let mut area := ""
  let mut table := false
  let mut needsRule := false
  let mut fence := none
  let mut comment := false
  let mut indexed := {}
  for raw in lines, i in [1:lines.length + 1] do
    let line := raw.trimAscii.toString
    if let some (marker, width) := fence then
      if line.length ≥ width && line.all marker then fence := none
      continue
    if comment then
      comment := !line.contains "-->"
      continue
    let indented := raw.startsWith "    " || (raw.dropWhile (· == ' ')).startsWith "\t"
    if indented && !line.isEmpty then
      if active then throw s!"{guide}:{i}: indented code inside index"
      continue
    if let some opener := fenceStart line then
      if active then throw s!"{guide}:{i}: code fence inside index"
      fence := some opener
      continue
    if line.contains "<!--" then
      if active then throw s!"{guide}:{i}: HTML comment inside index"
      comment := !line.contains "-->"
      continue
    if needsRule then
      unless separator (cells line) do throw s!"{guide}:{i}: missing table separator"
      needsRule := false
      table := true
    else if line == heading then
      if found then throw s!"{guide}:{i}: duplicate {heading}"
      active := true
      found := true
    else if active && line.startsWith "## " then active := false
    else if active && line.startsWith "### " then
      unless line.endsWith ending do throw s!"{guide}:{i}: invalid heading: {line}"
      area := ((line.drop 4).dropEnd ending.length).toString
      table := false
    else if active then
      let columns := cells line
      if line.isEmpty then table := false
      else if columns == header then needsRule := true
      else if table || (line.contains '|' && (columns.headD "").startsWith "[") then
        unless table do throw s!"{guide}:{i}: index entry outside a table"
        if area.isEmpty then throw s!"{guide}:{i}: entry before area heading"
        let some path := indexEntry (if modules then some area else none) columns
          | throw s!"{guide}:{i}: invalid {area} entry: {line}"
        if indexed.contains path then throw s!"{guide}:{i}: duplicate {path}"
        indexed := indexed.insert path area
  if needsRule then throw s!"{guide}: missing table separator"
  unless found do throw s!"{guide}: missing {heading}"
  return indexed

private def sampleIndex (rows : List String) : Except String (Std.HashMap String String) :=
  parseIndex "tests" "## Test index" " tests" false
    (["## Test index", "### Time tests", "| Test module | Coverage |", "|---|---|",
      "| [Runs](Runs.lean) | Windows |"] ++ rows)

#guard (sampleIndex ["  |[Runs](Runs.lean)| Again |"]).toOption.isNone
#guard (sampleIndex ["", "### Core tests", " |  [Runs](Runs.lean) | Again |"]).toOption.isNone
#guard (sampleIndex ["| [Runs](Bad.lean) | Wrong link |"]).toOption.isNone
#guard (sampleIndex ["| [Windows](Windows.lean) | A \\| B |"]).toOption.map (·.size) == some 2
#guard (sampleIndex ["[Runs](Runs.lean) | Again"]).toOption.isNone
#guard (sampleIndex ["| Windows | Missing link |"]).toOption.isNone
#guard (sampleIndex ["", "Test module | Coverage"]).toOption.isNone
#guard (sampleIndex ["", "Test module | Coverage", "[X](X.lean) | X"]).toOption.isNone
#guard (sampleIndex ["", "[X](X.lean) | X"]).toOption.isNone
#guard (sampleIndex ["", "Test module | Coverage", "---|---", "[X](X.lean) | X"]).toOption.isSome
#guard (sampleIndex ["## Notes", "## Test index"]).toOption.isNone
#guard (sampleIndex ["", "<!--", "Test module | Coverage", "---|---", "[X](X.lean) | X",
  "-->"]).toOption.isNone
#guard (sampleIndex ["", "```md", "Test module | Coverage", "---|---", "[X](X.lean) | X",
  "```"]).toOption.isNone
#guard (sampleIndex ["", "~~~", "## Notes", "~~~"]).toOption.isNone
#guard (sampleIndex ["", "    Test module | Coverage", "    ---|---", "    [X](X.lean) | X"]
  ).toOption.isNone
#guard (sampleIndex ["\t| [X](X.lean) | X |"]).toOption.isNone
#guard (parseIndex "tests" "## Test index" " tests" false
  ["````md", "```", "## Test index", "````", "<!--", "## Test index", "-->", "## Test index",
   "## Notes", "~~~", "## Test index", "~~~"]).toOption.isSome
#guard (sampleIndex ["", "| Previous | API | Add |", "## Notes", "| [Runs](Runs.lean) | More |"]
  ).toOption.map (·.size) == some 1

private def checkIndex (dir guide heading ending : String) (modules : Bool)
    (checkFile : System.FilePath → String → String → IO Unit) : IO Unit := do
  let lines := (← IO.FS.readFile guide).crlfToLf.splitOn "\n"
  let mut indexed ← IO.ofExcept (parseIndex guide heading ending modules lines)
  let count := indexed.size
  for file in ← System.FilePath.walkDir dir do
    if file.extension != some "lean" then continue
    let path := String.intercalate "/" (file.components.drop 2)
    let some area := indexed[path]? | throw <| IO.userError s!"{guide}: missing {path}"
    checkFile file path area
    indexed := indexed.erase path
  for (path, _) in indexed do throw <| IO.userError s!"{guide}: missing source file {path}"
  IO.println s!"Checked imports and index entries for {count} files in {dir}."

private def libraryPaths (imports : Array Lean.Name) : Except String (Array String) := do
  unless imports.contains `Gamelib do throw "missing root import Gamelib"
  for name in imports do
    if name.getRoot == `GamelibTest then throw s!"Gamelib imports test module {name}"
  let loaded := imports.filterMap fun name => do
    let suffix ← name.toString.dropPrefix? "Gamelib."
    return suffix.toString.replace "." "/" ++ ".lean"
  return loaded

#guard (libraryPaths #[`Init, `Gamelib, `Gamelib.Time]).toOption == some #["Time.lean"]
#guard (libraryPaths #[`Gamelib.Time]).toOption.isNone
#guard (libraryPaths #[`Gamelib, `GamelibTest]).toOption.isNone
#guard (libraryPaths #[`Gamelib, `GamelibTest.Core]).toOption.isNone

private def checkedImports (file : System.FilePath) : IO (Array Lean.Name) := do
  let source ← IO.FS.readFile file
  let header ← Lean.parseImports' source file.toString
  if let some name := CheckImports.duplicateImport? source header.imports then
    throw <| IO.userError s!"{file}: duplicate import {name}"
  return header.imports.map (·.module)

-- Read source headers so the manual can check proof coverage without loading mathlib.
private def checkProofImports : IO Unit := do
  let driver : System.FilePath := "../proofs/GamelibProofsTest.lean"
  let mut sources : Std.HashMap Lean.Name System.FilePath := ∅
  for file in ← System.FilePath.walkDir "../proofs/GamelibProofs" do
    if file.extension != some "lean" then continue
    let parts := (file.withExtension "").components.drop 2
    sources := sources.insert (parts.foldl Lean.Name.str .anonymous) file
  let mut reached : Std.HashSet Lean.Name := ∅
  let mut pending := [driver]
  repeat
    let file :: rest := pending | break
    pending := rest
    for name in ← checkedImports file do
      if name.getRoot != `GamelibProofs || reached.contains name then continue
      let some source := sources[name]?
        | throw <| IO.userError s!"{file}: import {name} has no source in ../proofs/GamelibProofs"
      reached := reached.insert name
      pending := source :: pending
  for (name, file) in sources do
    unless reached.contains name do
      throw <| IO.userError s!"{driver}: import {name} to include {file} in the axiom check"
  IO.println s!"Checked imports for {reached.size} optional proof modules."

private def checkModules (imports : Array Lean.Name) : IO Unit := do
  discard <| checkedImports "../Gamelib.lean"
  let loaded ← IO.ofExcept (libraryPaths imports)
  let paths := Std.HashSet.ofArray loaded
  checkIndex "../Gamelib" "../docs/Modules.md" "## Module index" " modules" true fun file path _ => do
    discard <| checkedImports file
    unless paths.contains path do throw <| IO.userError s!"Gamelib does not import {file}"
  for path in loaded do
    unless ← System.FilePath.pathExists s!"../Gamelib/{path}" do
      throw <| IO.userError s!"Imported module has no source file {path}"

private def testArea (name : Lean.Name) : Option String :=
  match name.components with
  | [`Gamelib] => some "Integration"
  | `Gamelib :: area :: _ => some area.toString
  | _ => none

#guard testArea `Gamelib == some "Integration"
#guard testArea `Gamelib.Time.Runs.Basic == some "Time"
#guard testArea `GamelibTest.Time == none

private def matchesArea (area : String) (areas : Array String) : Bool :=
  if areas.contains "Integration" then area == "Integration" else areas.contains area

#guard matchesArea "Time" #["Core", "Time"]
#guard !matchesArea "Time" #["Core", "Integration", "Time"]
#guard matchesArea "Integration" #["Time", "Integration"]

/-- One design can have several files in a folder of its own. They import each other, and all other test files are self-contained. -/
private def sameDesign (file other : Lean.Name) : Bool :=
  let folder := file.getPrefix
  2 ≤ folder.components.length && folder == other.getPrefix && file != other

#guard !sameDesign `GamelibTest.Runs `GamelibTest.Core

private def testImports (library : Std.HashSet Lean.Name) (names : Array Lean.Name)
    (file : Lean.Name := `GamelibTest.File) : Except String (Array String) := do
  let mut areas := #[]
  for name in names do
    if name.getRoot == `GamelibTest && !sameDesign file name then
      throw s!"a test file imports only files of its own folder, found import {name}"
    if let some area := testArea name then
      unless library.contains name do throw s!"unknown library import {name}"
      areas := areas.push area
  return areas

#guard (testImports {`Gamelib.Time.Runs} #[`Init, `Gamelib.Time.Runs]).toOption == some #["Time"]
#guard (testImports {`Gamelib} #[`Gamelib, `GamelibTest]).toOption.isNone
#guard (testImports {`Gamelib} #[`Gamelib, `GamelibTest.Core]).toOption.isNone
#guard (testImports {`Gamelib.Time.Runs} #[`Gamelib.Time.Missing]).toOption.isNone

/-- The areas of a test file, with the areas of the files of the same design that it imports. -/
private partial def testAreas (library : Std.HashSet Lean.Name) (file : System.FilePath) : IO (Array String) := do
  let name := ((file.withExtension "").components.drop 1).foldl Lean.Name.str .anonymous
  let names ← checkedImports file
  let mut areas ← IO.ofExcept <| (testImports library names name).mapError (fun msg => s!"{file}: {msg}")
  for other in names do
    if sameDesign name other then areas := areas ++ (← testAreas library (Lean.modToFilePath ".." other "lean"))
  return areas

/-- A complete brief lies in a folder for designs. It must state its aims, or nobody can say what a play test must show. -/
private def lacksAims (file : System.FilePath) (source : String) : Bool :=
  3 < file.components.length && source.contains "guardBrief (" && !source.contains "guardBriefAims "

#guard !lacksAims "../GamelibTest/A.lean" "run_cmd guardBrief (keys) rows"

/-- The checks that a design misses. A design is one file or all files of its folder. `source` holds the text of all its files. -/
private def lacksWhole (source : String) : List String :=
  if !source.contains "guardBriefAims " then [] else
  ["guardBriefWhole ","guardBriefUnits ","guardBriefBorrowed "].filter (!source.contains ·)

#guard lacksWhole "guardBriefAims rows\n  guardBriefUnits [] l" == ["guardBriefWhole ","guardBriefBorrowed "]
#guard lacksWhole "#guard true" == []

private def checkDesigns : IO Unit := do
  let mut designs : Std.HashMap String String := ∅
  for file in ← System.FilePath.walkDir "../GamelibTest" do
    if file.extension != some "lean" then continue
    let parts := file.components.drop 2
    let key := match parts with
      | [_] => none
      | area :: folder :: _ => some s!"{area}/{folder}"
      | [] => none
    if let some key := key then designs := designs.insert key (designs.getD key "" ++ (← IO.FS.readFile file))
  let mut issues := #[]
  for (key,source) in designs do
    for c in lacksWhole source do issues := issues.push s!"GamelibTest/{key} has no {c.trimAscii}"
  unless issues.isEmpty do throw <| IO.userError ("\n".intercalate (issues.qsort (· < ·)).toList)
  IO.println s!"Checked {designs.size} designs for the parts that a builder needs."

private def checkTests (library : Std.HashSet Lean.Name) : IO Unit :=
  checkIndex "../GamelibTest" "../GamelibTest/README.md" "## Test index" " tests" false
    fun file _ area => do
      if lacksAims file (← IO.FS.readFile file) then throw <| IO.userError s!"{file}: a brief without guardBriefAims"
      let areas ← testAreas library file
      unless matchesArea area areas do
        throw <| IO.userError s!"{file}: indexed under {area}, imports {areas}"

run_cmd checkModules (← Lean.getEnv).header.moduleNames
run_cmd checkTests (Std.HashSet.ofArray (← Lean.getEnv).header.moduleNames)
run_cmd checkDesigns
run_cmd checkProofImports
