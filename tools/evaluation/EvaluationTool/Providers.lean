import EvaluationTool.Common

/-! Request one structured response from a local CLI. Keep each session in a temporary directory. -/

namespace EvaluationTool.Providers
open Lean System

private def failure (detail : String) : String := Id.run do
  let msg := detail.toLower
  for (reason, terms) in [
    ("Check CLI authentication", ["401", "not logged in", "login required", "unauthorized",
      "authentication", "invalid api key", "/login"]),
    ("Check the provider usage limit", ["429", "quota", "rate limit", "usage limit",
      "hit your limit", "credit balance"]),
    ("Check CLI flags", ["unknown option", "unexpected argument", "invalid option"]),
    ("Check the response schema", ["structured_output", "json schema"]),
    ("The provider is unavailable", ["overloaded", "connection error", "503", "529"])] do
    if terms.any (fun term => msg.contains term) then return reason
  return "The CLI did not report a recognized cause"

private def environment (dir : FilePath) : Array (String × Option String) :=
  #[("PWD", some dir.toString)] ++
    #["LD_LIBRARY_PATH", "OLDPWD", "INIT_CWD", "CLAUDE_PROJECT_DIR", "CODEX_WORKSPACE_ROOT", "CODEX_THREAD_ID",
      "CLAUDE_CODE_SESSION_ID", "GIT_DIR", "GIT_COMMON_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE",
      "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_PREFIX"].map (·, none)

private def start (dir : FilePath) (cmd : String) (args : Array String) (input : String) :
    IO (IO.Process.Child {stdin := .null, stdout := .piped, stderr := .piped} ×
      Task (Except IO.Error Unit)) := do
  let child ← IO.Process.spawn {
    cmd, args, cwd := some dir, env := environment dir, setsid := true
    stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  let writer ← IO.asTask (stdin.putStr input *> stdin.flush) .dedicated
  return (child, writer)

private def execute (dir : FilePath) (cmd : String) (args : Array String)
    (input : String) (timeout : Nat) : IO String := do
  let (child, writer) ← start dir cmd args input
  let pid := child.pid
  -- Drain both pipes while writing large image messages.
  let stdout ← IO.asTask child.stdout.readToEnd .dedicated
  let stderr ← IO.asTask child.stderr.readToEnd .dedicated
  let exited ← IO.asTask child.wait .dedicated
  let deadline := (← IO.monoMsNow) + 1000 * timeout
  while !(← IO.hasFinished exited) || !(← IO.hasFinished stdout) ||
      !(← IO.hasFinished stderr) || !(← IO.hasFinished writer) do
    if (← IO.monoMsNow) >= deadline then
      -- A launcher can exit while a descendant still holds a pipe.
      let _ ← IO.Process.output { cmd := "kill", args := #["-KILL", "--", s!"-{pid}"] }
      let _ ← IO.wait exited
      throw (IO.userError s!"Provider timed out after {timeout} seconds")
    IO.sleep 10
  let status ← IO.ofExcept exited.get
  let out ← IO.ofExcept stdout.get
  let err ← IO.ofExcept stderr.get
  unless status == 0 do
    throw (IO.userError s!"Provider exited with {status}. {failure (err ++ out)}")
  IO.ofExcept writer.get
  return out

/-- Read the CLI version without a request or an asset. -/
def version (cmd : String) (timeout : Nat) : IO String := IO.FS.withTempDir fun dir => do
  ensure (timeout > 0) "Use a positive timeout"
  let value := (← execute dir cmd #["--version"] "" timeout).trimAscii.toString
  ensure (!Gamelib.Evaluation.isBlank value && value.length ≤ 512 && !value.contains "\n")
    "Expected one CLI version line"
  return value

private def base64 (data : ByteArray) : String := Id.run do
  let abc := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8
  let mut out := ByteArray.emptyWithCapacity ((data.size + 2) / 3 * 4)
  for i in [0:data.size:3] do
    let a := data[i]!.toNat
    let b := if i+1 < data.size then data[i+1]!.toNat else 0
    let c := if i+2 < data.size then data[i+2]!.toNat else 0
    out := out.push abc[a / 4]!
    out := out.push abc[(a % 4) * 16 + b / 16]!
    out := out.push (if i+1 < data.size then abc[(b % 16) * 4 + c / 64]! else 61)
    out := out.push (if i+2 < data.size then abc[c % 64]! else 61)
  return String.fromUTF8! out

private def extension (path : FilePath) : String :=
  let ext := (path.extension.getD "").toLower
  if ["png", "jpg", "jpeg", "gif", "webp"].contains ext then ext else ""

private def imageBlock (path : FilePath) : IO Json := do
  let ext := extension path
  ensure (!ext.isEmpty) "Unsupported Claude image extension"
  let kind := if ext == "jpg" then "jpeg" else ext
  let payload := base64 (← IO.FS.readBinFile path)
  return Json.mkObj [("type", "image"), ("source", Json.mkObj [
    ("type", "base64"), ("media_type", toJson ("image/" ++ kind)), ("data", toJson payload)])]

private def codex (cmd : String) (dir : FilePath) (prompt : String) (schema : Json)
    (model : Array String) (timeout : Nat) (images : Array FilePath) : IO Json := do
  writeJson (dir / "schema.json") schema
  let mut args := #["exec", "--skip-git-repo-check", "--ephemeral", "--ignore-user-config",
    "--no-subagents", "--sandbox", "read-only", "-c", "approval_policy=\"never\"",
    "-c", "web_search=\"disabled\"", "--output-schema", "schema.json",
    "--output-last-message", "response.json"] ++ model
  for feature in ["shell_tool", "unified_exec", "apps", "plugins", "hooks",
      "image_generation", "view_image", "multi_agent_v2"] do
    args := args ++ #["--disable", feature]
  for image in images, i in [:images.size] do
    let name := (FilePath.mk s!"image-{i+1}").withExtension (extension image)
    IO.FS.writeBinFile (dir / name) (← IO.FS.readBinFile image)
    args := args ++ #["--image", name.toString]
  let _ ← execute dir cmd (args.push "-") prompt timeout
  malformed (readJson (dir / "response.json"))

private def claude (cmd : String) (dir : FilePath) (prompt : String) (schema : Json)
    (model : Array String) (timeout : Nat) (images : Array FilePath) : IO Json := do
  let args := #["-p", "--tools", "", "--restricted", "--safe-mode", "--permission-mode",
    "dontAsk", "--strict-mcp-config", "--no-session-persistence", "--json-schema",
    schema.compress] ++ model
  let result ← if images.isEmpty then do
      let text ← execute dir cmd (args ++ #["--output-format", "json"]) prompt timeout
      malformed (parseJson text)
    else do
      let content := (← images.mapM imageBlock).push (Json.mkObj [
        ("type", "text"), ("text", toJson prompt)])
      let message := Json.mkObj [("type", "user"), ("message", Json.mkObj [
        ("role", "user"), ("content", .arr content)])]
      let stream ← execute dir cmd (args ++ #["--input-format", "stream-json",
        "--output-format", "stream-json", "--verbose"]) (message.compress ++ "\n") timeout
      let mut results := #[]
      for line in stream.splitOn "\n" do
        unless line.trimAscii.isEmpty do
          let record ← malformed (parseJson line)
          if record.getObjValD "type" == "result" then results := results.push record
      ensure (results.size == 1) "Expected one Claude result event"
      pure results[0]!
  ensure (result.getObjValD "type" == "result") "Expected a Claude result event"
  unless result.getObjValD "subtype" == "success" &&
      [Json.null, .bool false].contains (result.getObjValD "is_error") do
    let error := IO.userError s!"Claude failed. {failure result.compress}"
    -- The model answered, but never in the shape of the schema.
    if ((result.getObjValAs? String "subtype").toOption.getD "").contains "structured_output" then malformed (throw error) else throw error
  return result.getObjValD "structured_output"

/-- Use the supplied executable for offline protocol tests. -/
def askWith (cmd engine prompt : String) (schema : Json) (model : Option String)
    (timeout : Nat) (images : Array FilePath) : IO Json := do
  ensure (timeout > 0) "Use a positive timeout"
  let options ← match model with
    | none => pure #[]
    | some name => do
      ensure (!Gamelib.Evaluation.isBlank name && !name.startsWith "-") "Invalid model"
      pure #["--model", name]
  IO.FS.withTempDir fun dir => do
    let result ← match engine with
      | "codex" => codex cmd dir prompt schema options timeout images
      | "claude" => claude cmd dir prompt schema options timeout images
      | _ => throw (IO.userError "Unknown provider")
    malformed (ensure result.getObj?.isOk "Expected a structured JSON object")
    return result

/-- Run one non-interactive CLI request. The timeout is in seconds. Do not retry failures. -/
def ask (engine prompt : String) (schema : Json) (model : Option String)
    (timeout : Nat) (images : Array FilePath) : IO Json :=
  askWith engine engine prompt schema model timeout images

end EvaluationTool.Providers
