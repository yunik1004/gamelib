import EvaluationTool.Calls
import EvaluationTool.Command
import Gamelib.Verification.Evaluation.Review
import Lean.Elab.ParseImportsFast

/-! Review a whole brief with one command. The tool exports the brief, asks a reader for weaknesses, checks each quote, and asks a checker to refute each finding. The author supplies only the brief.

The result is an opinion in a folder of its own. It changes no brief and no sample. -/

namespace EvaluationTool.Review
open Lean System Gamelib.Evaluation.Review
open Gamelib.DesignDoc (Brief)
open Gamelib.DesignDoc.Brief (Export)

/-! ## Export -/

private partial def projectOf (dir : FilePath) : IO FilePath := do
  for name in ["lakefile.toml","lakefile.lean"] do if ← (dir / name).pathExists then return dir
  let some up := dir.parent | throw (IO.userError "The brief belongs to no Lake project")
  ensure (up != dir) "The brief belongs to no Lake project"
  projectOf up

/-- A brief file, the folder of its project and its module. -/
structure Source where
  file : FilePath
  root : FilePath
  module : String

def locate (file : FilePath) : IO Source := do
  ensure (file.extension == some "lean" && (← file.pathExists)) "Expected a Lean file with a brief"
  let file ← IO.FS.realPath file
  let some dir := file.parent | throw (IO.userError "Expected a Lean file with a brief")
  let root ← projectOf dir
  let parts := (file.withExtension "").components.drop root.components.length
  return ⟨file,root,".".intercalate parts⟩

/-- The copy that writes its own text. Its guards do nothing, so a brief with a fault can be read too. -/
def copyOf (s : Source) (text : String) (out : FilePath) (pick : String) : IO String := do
  let (_,state,messages) ← Parser.parseHeader (Parser.mkInputContext text s.file.toString)
  ensure (!messages.hasErrors) "The imports of the brief have an error"
  let header := String.Pos.Raw.extract text 0 state.pos
  let body := String.Pos.Raw.extract text state.pos text.rawEndPos
  return s!"import Gamelib.Tactic.Brief.Export\n{header}\nopen scoped Gamelib.DesignDoc.Brief.Export.Quiet\n{body}\n" ++
    s!"#export_brief {reprStr out.toString} {reprStr s.root.toString} {s.module} {reprStr pick}\n"

/-- Compile the copy with the project of the brief and read its text. This calls no provider. -/
def exportBrief (s : Source) (pick : String := "") : IO Export := IO.FS.withTempDir fun dir => do
  let out := dir / "brief.json"
  let copy := dir / "Copy.lean"
  let text ← copyOf s (← IO.FS.readFile s.file) out pick
  IO.FS.writeFile copy text
  let lake (args : Array String) : IO String := do
    let r ← IO.Process.output {cmd := "lake", args, cwd := some s.root}
    ensure (r.exitCode == 0) s!"The brief does not compile, or it cannot be read:\n{((r.stdout ++ r.stderr).takeEnd 3000).toString}"
    return r.stdout
  -- Lake builds only what the brief itself imports, and the copy takes its place. `lake lean` would build the whole library of the project.
  let setup := dir / "setup.json"
  IO.FS.writeFile setup (← lake #["setup-file",s.file.toString,(toJson (← parseImports' text s.file.toString)).compress])
  discard <| lake #["env","lean","--setup",setup.toString,copy.toString]
  ensure (← out.pathExists) "The brief gave no text"
  IO.ofExcept (fromJson? (← readJson out))

/-! ## Plan -/

/-- All that decides the calls. `earlier` holds the open findings of the last review. -/
structure Plan where
  reader : Endpoint
  checker : Endpoint
  language : String := "English"
  /-- About the letters of one part. -/
  size : Nat := 150000
  number : Nat := 1
  date : String
  earlier : List Finding := []
  versions : Json := Json.null
  deriving ToJson, FromJson

private def forget {α : Type} (x : Except String α) : Except String Unit := x.map fun _ => ()

private def readers (x : Export) (p : Plan) : List (String × Option Export.Part) :=
  (x.parts p.size).mapIdx (fun i t => (s!"part-{i+1}",some t)) ++ if x.rows.length < 2 then [] else [("whole",none)]
private def readCall (x : Export) (p : Plan) (name : String) (part : Option Export.Part) : Call :=
  {id := s!"read-{name}", who := p.reader, prompt := readPrompt x part p.language, schema := readSchema (match part with | some t => t.rows | none => x.rows.map (·.key)), valid := fun j =>
    forget (readAnswer j)}
private def checkCall (x : Export) (p : Plan) (name : String) (part : Option Export.Part) (new old : List Named) : Call :=
  {id := s!"check-{name}", who := p.checker, prompt := checkPrompt x part new old p.language, schema := checkSchema new old, valid := fun j => forget (readChecked j)}
private def controlCall (x : Export) (p : Plan) : Option (Call × List (String × String)) := (damage x).map fun (bad,places) => ({readCall bad p "whole" none with id := "control"},places)
private def joinCall (p : Plan) (l : List Named) : Call := {id := "join", who := p.checker, prompt := joinPrompt l, schema := joinSchema l, valid := fun j => forget (readGroups j)}

/-- The checkers. Each one gets the full text of a part, so it can refute the findings of the overview about the same rows too. -/
private def checkers (x : Export) (p : Plan) : List (String × Option Export.Part) := (readers x p).filter (·.2.isSome)
/-- The most calls of a review without a second try: each reader, the control, each checker, and with several parts the search for doubles. -/
def calls (x : Export) (p : Plan) : Nat := let n := (checkers x p).length; (readers x p).length + (if (damage x).isSome then 1 else 0) + n + if 1 < n then 1 else 0

/-- The calls that are known before the first answer, and the greatest part of the later ones without their findings. -/
def known (x : Export) (p : Plan) : List Call × List Call :=
  let first := (readers x p).map fun (n,t) => readCall x p n t
  (first ++ ((controlCall x p).map (·.1)).toList,((checkers x p).map fun (n,t) => checkCall x p n t [] []) ++ if 1 < (checkers x p).length then [joinCall p []] else [])

private def size (l : List Call) : Nat := (l.map fun c => callBytes c.prompt c.schema).sum
/-- About the bytes of a whole review. The findings are unknown, so each later call gets 6000 bytes for them. -/
def bytes (x : Export) (p : Plan) : Nat := let (a,b) := known x p; size a + size b + 6000*b.length

/-! ## Review -/

/-- Carry out all steps. `ask` gives `none` if no readable answer came. -/
def carryOut (x : Export) (p : Plan) (ask : Call → IO (Option Json)) : IO Report := do
  let flatText := flat x.text
  let rows := x.rows.map (·.key)
  let mut found : List (String × List Finding) := []
  let mut strengths : List Strength := []
  let mut unread : List String := []
  let l := readers x p
  for (name,part) in l do
    match ← ask (readCall x p name part) with
    | some j =>
      let (fs,ss) ← IO.ofExcept (readAnswer j)
      found := found ++ [(name,fs)]
      strengths := strengths ++ ss.filter fun s => rows.contains s.row && quoted flatText s.quote && !Gamelib.Evaluation.isBlank s.good
    | none => unread := unread ++ [match part with | some t => s!"rows {", ".intercalate t.rows}" | none => "the view of the whole"]
  let control ← match controlCall x p with
    | none => pure none
    | some (c,places) => do
      match ← ask c with
      | some j => pure (some (noticed places (← IO.ofExcept (readAnswer j)).1))
      | none => pure none
  let (good,lost) := sift rows flatText (found.flatMap (·.2)) p.earlier
  let mut dropped := lost
  let mut kept : List (Named × Verdict) := []
  let mut said : List (Finding × Bool × String) := []
  let mut left := p.earlier.filter fun f => rows.contains f.row
  let mut first := 1
  let mut waiting := good
  for (name,part) in checkers x p do
    let inside (f : Finding) := part.any (·.rows.contains f.row)
    let mine := waiting.filter inside
    waiting := waiting.filter (!inside ·)
    let here := left.filter inside
    left := left.filter (!inside ·)
    if mine.isEmpty && here.isEmpty then continue
    let new := named "F" mine first
    let old := named "O" here
    first := first+mine.length
    let c ← match ← ask (checkCall x p name part new old) with | some j => IO.ofExcept (readChecked j) | none => pure {}
    let (k,d) := c.apply new
    kept := kept ++ k
    dropped := dropped ++ d
    said := said ++ old.filterMap fun (n,f) => (c.earlier.lookup n).map fun v => (f,v)
  if 1 < kept.length && 1 < (checkers x p).length then
    if let some j ← ask (joinCall p (kept.map (·.1))) then
      let (k,d) := join (← IO.ofExcept (readGroups j)) kept
      kept := k
      dropped := dropped ++ d
  let since := p.earlier.map fun f =>
    let s := sinceOf rows flatText f (said.lookup f)
    -- A reader who names the same passage again knows more than one sentence of the checker.
    (f,if s matches .fixed _ then if lost.any (fun (g,d) => d == .double && g.same f) then .open_ "A reader found it again." else s else s)
  return { name := x.name, mark := x.mark, number := p.number, date := p.date, reader := endpointName p.reader.1 p.reader.2, checker := endpointName p.checker.1 p.checker.2
           findings := kept.map fun (n,v) => ⟨n.2,v⟩, strengths := strengths.eraseDups, since, dropped, unread, control}

/-! ## Saved reviews -/

private def titles (x : Export) : List (String × String) := x.rows.map fun r => (r.key,r.title)

private def readPlan (out : FilePath) : IO (Export × Plan) := do
  return (← IO.ofExcept (fromJson? (← readJson (out / "brief.json"))),← IO.ofExcept (fromJson? (← readJson (out / "plan.json"))))

/-- Compute the report again from the saved calls. Call no provider. -/
def replayReview (out : FilePath) : IO Report := do
  let (x,p) ← readPlan out
  let r ← carryOut x p fun c => do
    let some a ← savedAnswer out c | throw (IO.userError s!"The call {c.id} is missing. This review is not finished")
    return a
  ensure ((← readJson (out / "review.json")) == toJson r) "The saved review differs"
  ensure ((← IO.FS.readFile (out / "review.md")) == r.text (titles x)) "The saved report differs"
  return r

/-- Ask the remaining calls and write the report. At most `most` calls in this run. -/
def finish (ask : Ask) (timeout most : Nat) (out : FilePath) : IO Report := do
  let (x,p) ← readPlan out
  let need := calls x p-(← savedCalls out)
  ensure (need ≤ most) s!"This review can need {need} more calls, and the cap is {most}"
  let r ← carryOut x p (askSaved (capped most (← IO.mkRef 0) ask) timeout (← IO.mkRef (most-need)) out)
  writeJson (out / "review.json") (toJson r)
  IO.FS.writeFile (out / "review.md") (r.text (titles x))
  return r

/-! ## Command line -/

structure Options where
  file : Option FilePath := none
  pick : String := ""
  reader : Option Endpoint := none
  checker : Option Endpoint := none
  language : String := "English"
  timeout : Nat := 900
  most : Option Nat := none
  out : Option FilePath := none
  replay : Option FilePath := none
  again : Bool := false
  dry : Bool := false

def usage : String := "evaluate review BRIEF.lean --reader provider[:MODEL] [--checker provider[:MODEL]] [--dry-run]\n" ++
  "  [--brief NAME] [--language NAME] [--max-calls N] [--timeout SECONDS] [--out DIRECTORY] [--again]\nevaluate review --replay DIRECTORY"

private def positive (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "Expected a natural number")
  ensure (0 < n) "Expected a positive number"
  return n

def options : List String → Options → IO Options
  | [],o => do
    if o.replay.isSome then ensure (o.file.isNone && o.out.isNone && o.reader.isNone && !o.dry && !o.again && o.most.isNone) "Use --replay alone"
    else
      ensure o.file.isSome usage
      ensure (o.dry || o.reader.isSome) "Name the provider that may read the brief with --reader, or use --dry-run"
    return o
  | "--reader" :: e :: rest,o => do
    ensure o.reader.isNone "Supply --reader only once"
    options rest {o with reader := some (← endpoint e)}
  | "--checker" :: e :: rest,o => do
    ensure o.checker.isNone "Supply --checker only once"
    options rest {o with checker := some (← endpoint e)}
  | "--brief" :: n :: rest,o => options rest {o with pick := n}
  | "--language" :: n :: rest,o => do
    ensure (!Gamelib.Evaluation.isBlank n && !n.contains '\n') "Expected the name of a language"
    options rest {o with language := n}
  | "--out" :: dir :: rest,o => do
    ensure o.out.isNone "Supply --out only once"
    options rest {o with out := some dir}
  | "--replay" :: dir :: rest,o => do
    ensure o.replay.isNone "Supply --replay only once"
    options rest {o with replay := some dir}
  | "--max-calls" :: n :: rest,o => do
    ensure o.most.isNone "Supply --max-calls only once"
    options rest {o with most := some (← positive n)}
  | "--timeout" :: n :: rest,o => do options rest {o with timeout := ← positive n}
  | "--again" :: rest,o => options rest {o with again := true}
  | "--dry-run" :: rest,o => options rest {o with dry := true}
  | arg :: rest,o => do
    ensure (!arg.startsWith "--") s!"Unknown or incomplete option: {arg}"
    ensure o.file.isNone usage
    options rest {o with file := some arg}

/-- The reviews of a folder, the last one first. -/
private def reviews (dir : FilePath) : IO (List (Nat × FilePath)) := do
  unless ← dir.pathExists do return []
  let l ← (← dir.readDir).toList.filterMapM fun f => do match f.fileName.toNat? with
    | some n => if ← (f.path / "plan.json").pathExists then return some (n,f.path) else return none
    | none => return none
  return l.mergeSort fun a b => b.1 ≤ a.1

private def finished (dir : FilePath) : IO Bool := (dir / "review.json").pathExists

private def announce (say : String → IO Unit) (x : Export) (p : Plan) (most : Nat) : IO Unit := do
  let spare := most-calls x p
  say s!"{x.name}: {x.rows.length} rows, {x.items.length} definitions, mark {x.mark}."
  say s!"Reader: {endpointName p.reader.1 p.reader.2}. Checker: {endpointName p.checker.1 p.checker.2}."
  say s!"At most {calls x p} calls and about {bytes x p} bytes. {spare} more calls can repeat an unreadable answer. Cap: {most} calls."

/-- Run `review`. `read` exports the brief. The exit code is zero if each part got an answer, whatever the findings say. -/
def main (ask : Ask) (version : Version) (say : String → IO Unit) (args : List String) (date : IO String) (read : Source → String → IO Export := fun s n => exportBrief s n) : IO UInt32 := do
  let o ← options args {}
  let done (out : FilePath) (r : Report) : IO UInt32 := do
    say (← IO.FS.readFile (out / "review.md"))
    say s!"Saved in {out}."
    return if r.unread.isEmpty then 0 else 1
  if let some dir := o.replay then return ← done dir (← replayReview dir)
  let some file := o.file | throw (IO.userError usage)
  let source ← locate file
  let x ← read source o.pick
  ensure (!x.rows.isEmpty) "The brief has no row"
  let reader := o.reader.getD ("claude",none)
  let dir := o.out.getD (source.root / "reviews" / (if o.pick.isEmpty then source.module else s!"{source.module}.{o.pick}"))
  let past ← reviews dir
  let last ← past.findM? fun (_,d) => finished d
  let earlier ← match last with
    | some (_,d) => do
      let r : Report ← IO.ofExcept (fromJson? (← readJson (d / "review.json")))
      pure r.open_
    | none => pure []
  let p : Plan := {reader, checker := o.checker.getD reader, language := o.language, number := (past.head?.map (·.1)).getD 0+1, date := ← date, earlier}
  let most := o.most.getD (calls x p+2)
  if o.dry then
    let (first,later) := known x p
    for (c,i) in first.zipIdx do showCall say (i+1) c.id c.who.1 c.who.2 c.prompt c.schema
    say s!"Later calls: {", ".intercalate (later.map (·.id))}. They repeat the text of their part and add the findings."
    announce say x p most
    say "Dry run. Nothing was sent."
    return 0
  let versions := Json.mkObj (← [p.reader.1,p.checker.1].eraseDups.mapM fun e => return (e,Json.str (← version e o.timeout)))
  let p := {p with versions}
  if let some (_,d) := past.head? then
    let (y,q) ← readPlan d
    let same := y == x && q.reader == p.reader && q.checker == p.checker && q.language == p.language && q.versions == p.versions
    if same && !(← finished d) then
      announce say x q most
      say s!"Going on with the unfinished review {q.number}."
      return ← done d (← finish ask o.timeout most d)
    if y.mark == x.mark && !o.again && (← finished d) then
      say "The brief did not change since this review. Use --again for another one."
      return ← done d (← replayReview d)
  announce say x p most
  ensure (calls x p ≤ most) s!"This review can need {calls x p} calls, and the cap is {most}"
  let out := dir / toString p.number
  IO.FS.createDirAll dir
  discard <| IO.Process.run {cmd := "mkdir", args := #["-m","700","--",out.toString]}
  IO.FS.createDir (out / "calls")
  writeJson (out / "brief.json") (toJson x)
  writeJson (out / "plan.json") (toJson p)
  done out (← finish ask o.timeout most out)

end EvaluationTool.Review
