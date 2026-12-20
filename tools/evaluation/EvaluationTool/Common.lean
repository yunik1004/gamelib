import Gamelib.Verification.Evaluation

/-! Read and write UTF-8 JSON. Lean rejects duplicate object keys during parsing. -/

namespace EvaluationTool
open Lean System

def parseJson (s : String) : IO Json := IO.ofExcept (Json.parse s)

def readJson (file : FilePath) : IO Json := do
  parseJson (← IO.FS.readFile file)

def writeJson (file : FilePath) (value : Json) : IO Unit :=
  IO.FS.writeFile file (value.compress ++ "\n")

def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

end EvaluationTool
