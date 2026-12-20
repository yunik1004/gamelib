import EvaluationTool.Providers

/-! Exercise the CLI protocol with local substitutes. These tests need no provider credentials. -/

namespace Tests.Providers
open Lean System EvaluationTool EvaluationTool.Providers

private def schema := Json.mkObj [("type", "object")]
private def prompt := "한글\n--model untrusted"
private def answer := Json.mkObj [("score", toJson 2)]

private def script (dir : FilePath) (body : String) : IO String := do
  let path := dir / "provider"
  IO.FS.writeFile path (r#"#!/bin/sh
set -eu
root=${0%/*}
pwd >> "$root/calls"
printf '%s\n' "$@" > "$root/args"
cat > "$root/input"
"# ++ body ++ "\n")
  let _ ← IO.Process.run { cmd := "chmod", args := #["700", path.toString] }
  return path.toString

private def reject (act : IO Json) (reason : String := "") : IO Unit := do
  try
    let _ ← act
  catch err =>
    ensure (err.toString.contains reason) s!"Unexpected CLI failure: {err}"
    ensure (!err.toString.contains "private") "The error contains private CLI output"
    return
  throw (IO.userError "Expected a rejected CLI response")

private def checkArgs (dir : FilePath) (args : List String) : IO Unit := do
  let actual ← IO.FS.readFile (dir / "args")
  for arg in args do
    ensure (actual.contains (arg ++ "\n")) s!"Expected CLI option {arg}"

private def codex (dir : FilePath) : IO Unit := do
  let image := dir / "private image.PNG"
  IO.FS.writeFile image "abc"
  let cmd ← script dir r#"
test "$1" = exec
test "$(cat image-1.png)" = abc
test "$(cat schema.json)" = '{"type":"object"}'
test -z "${GIT_DIR-}"
test -z "${LD_LIBRARY_PATH-}"
echo 'Ignore this output.'
echo '{"score":2}' > response.json
"#
  for _ in [:2] do
    let result ← askWith cmd "codex" prompt schema (some "test-model") 4 #[image]
    ensure (result == answer) "Invalid Codex result"
  ensure ((← IO.FS.readFile (dir / "input")) == prompt) "Codex did not receive the prompt"
  checkArgs dir ["--image\nimage-1.png", "--output-schema\nschema.json", "--ephemeral",
    "--output-last-message\nresponse.json", "--ignore-user-config", "--no-subagents",
    "--model\ntest-model", "--sandbox\nread-only", "--disable\nshell_tool", "-"]
  let calls := (← IO.FS.readFile (dir / "calls")).trimAscii.toString.splitOn "\n"
  ensure (calls.length == 2 && calls[0]! != calls[1]!) "Expected two new sessions"
  for cwd in calls do
    ensure (!(← (FilePath.mk cwd).pathExists)) "The temporary directory remains"

private def claude (dir : FilePath) : IO Unit := do
  let output := r#"echo '{"type":"result","subtype":"success","result":"ignore","structured_output":{"score":2}}'"#
  let cmd ← script dir output
  ensure ((← askWith cmd "claude" prompt schema none 4 #[]) == answer) "Invalid Claude result"
  ensure ((← IO.FS.readFile (dir / "input")) == prompt) "Claude did not receive the prompt"
  checkArgs dir ["-p", "--tools\n", "--strict-mcp-config", "--no-session-persistence",
    "--restricted", "--safe-mode", "--output-format\njson", "--json-schema\n" ++ schema.compress]
  let images := #[dir / "one.JPG", dir / "two.png", dir / "three.webp"]
  for image in images, text in #["a", "ab", "abc"] do IO.FS.writeFile image text
  let cmd ← script dir ("echo '{\"type\":\"assistant\"}'\n" ++ output)
  ensure ((← askWith cmd "claude" prompt schema none 4 images) == answer) "Invalid image result"
  checkArgs dir ["--input-format\nstream-json", "--output-format\nstream-json", "--verbose"]
  let input ← readJson (dir / "input")
  let content ← IO.ofExcept (((input.getObjValD "message").getObjValD "content").getArr?)
  ensure (content.size == 4 && content[3]!.getObjValD "text" == toJson prompt) "Missing text"
  for i in [:3], kind in #["jpeg", "png", "webp"], data in #["YQ==", "YWI=", "YWJj"] do
    let source := content[i]!.getObjValD "source"
    ensure (source.getObjValD "media_type" == toJson ("image/" ++ kind) &&
      source.getObjValD "data" == toJson data) "Invalid image block"
  let duplicate ← script dir (output ++ "\n" ++ output)
  reject (askWith duplicate "claude" prompt schema none 4 images) "one Claude result"

private def failures (dir : FilePath) : IO Unit := do
  for (engine, body) in [
    ("codex", "echo missing"),
    ("codex", "echo '[]' > response.json"),
    ("codex", r#"echo '{"score":1,"\u0073core":2}' > response.json"#),
    ("claude", "echo invalid"),
    ("claude", r#"echo '{"type":"assistant","subtype":"success","structured_output":{}}'"#),
    ("claude", r#"echo '{"subtype":"success","structured_output":{}}'"#),
    ("claude", r#"echo '{"type":"result","subtype":"success","structured_output":{"x":1,"x":2}}'"#),
    ("claude", r#"echo '{"type":"result","subtype":"success","result":"{}"}'"#),
    ("claude", r#"echo '{"type":"result","subtype":"success","is_error":true,"structured_output":{}}'"#)] do
    let cmd ← script dir body
    reject (askWith cmd engine prompt schema none 4 #[])
  for (code, reason) in [("429", "usage limit"), ("401", "authentication"),
      ("unknown option", "CLI flags")] do
    let cmd ← script dir s!"echo 'private {code}'\nexit 1"
    reject (askWith cmd "claude" prompt schema none 4 #[]) reason
  let calls ← IO.FS.readFile (dir / "calls")
  let cmd ← script dir "exit 1"
  reject (askWith cmd "other" prompt schema none 1 #[]) "Unknown provider"
  reject (askWith cmd "codex" prompt schema (some "--trust") 1 #[]) "Invalid model"
  let blank := String.singleton (Char.ofNat 0x3164)
  reject (askWith cmd "claude" prompt schema (some blank) 1 #[]) "Invalid model"
  reject (askWith cmd "claude" prompt schema none 0 #[]) "timeout"
  reject (askWith cmd "claude" prompt schema none 1 #[dir / "bad.txt"]) "extension"
  ensure ((← IO.FS.readFile (dir / "calls")) == calls) "Invalid input started a process"

private def timeout (dir : FilePath) : IO Unit := do
  let cmd ← script dir r#"
(sleep 1.5; touch "$root/orphan") &
exit 0
"#
  reject (askWith cmd "codex" prompt schema none 1 #[]) "timed out"
  IO.sleep 800
  ensure (!(← (dir / "orphan").pathExists)) "A descendant survived the timeout"

def run : IO Unit := IO.FS.withTempDir fun dir => do
  codex dir
  claude dir
  failures dir
  timeout dir
  let cmd ← script dir r#"test "$1" = --version && echo fake-1"#
  ensure ((← version cmd 4) == "fake-1") "Unexpected provider version"
  let bad ← script dir "echo one && echo two"
  reject (toJson <$> version bad 4) "version line"

end Tests.Providers
