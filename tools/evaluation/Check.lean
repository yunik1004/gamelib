import Tests.Gate
import Tests.CrossCheck
import Tests.Command
import Tests.Workflow
import Tests.Compare
import Tests.Providers
import Tests.Media
import Tests.Clips
import Tests.Reading
import Tests.Table
import Tests.Talk
import Tests.Review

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
  Tests.Reading.run
  Tests.Talk.run
  Tests.Table.run
  Tests.Review.run
  IO.println "All twelve offline evaluation suites passed."
