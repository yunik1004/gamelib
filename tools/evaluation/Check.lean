import Tests.Gate
import Tests.CrossCheck
import Tests.Command
import Tests.Workflow
import Tests.Compare
import Tests.Providers
import Tests.Media
import Tests.Clips

/-! Test the evaluation tool without provider accounts or network access. -/

def main : IO Unit := do
  Tests.Command.run
  Tests.CrossCheck.run
  Tests.Gate.run
  Tests.Workflow.run
  Tests.Compare.run
  Tests.Providers.run
  Tests.Media.run
  Tests.Clips.run
  IO.println "All eight offline evaluation suites passed."
