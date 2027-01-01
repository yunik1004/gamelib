import Gamelib.Core.Budget
import Gamelib.Core.Checked
import Gamelib.Core.Foundation.Checks
import Gamelib.Core.Rate
import Gamelib.Presentation.Assembly.Audit
import Gamelib.Presentation.Feedback.Plan
import Gamelib.Presentation.Template
import Gamelib.Simulation.Equilibrium
import Gamelib.Simulation.Session
import Gamelib.Simulation.Strategy
import Gamelib.Tactic.Attr
import Gamelib.Time.Capacity.Overload
import Gamelib.Time.Clock
import Gamelib.Verification.Balance.Growth
import Gamelib.Verification.Cover.Basic
import Gamelib.Verification.Cover.Search
import Gamelib.Verification.Markov.Basic
import Gamelib.Verification.Model.Basic
import Gamelib.Verification.Model.CTL
import Gamelib.Verification.Model.Lasso

/-! The simp rules of the core, clocks, strategies, templates and checks. -/

attribute [game_simps]
  Gamelib.Inventory.add_iff
  Gamelib.Check.validate_iff
  Gamelib.Rate.compose_apply
  Gamelib.Budget.solvent_iff
  Gamelib.Template.derive_build
  Gamelib.CuePlan.issues_iff
  Gamelib.Assembly.mount_iff
  Gamelib.Session.reconnect_iff
  Gamelib.Contest.nash_iff
  Gamelib.Contest.balancedNash_iff
  Gamelib.Cursor.resume_ticks
  Gamelib.Capacity.overloads_iff
  Gamelib.Growth.firstJump_iff
  Gamelib.Model.valid_iff
  Gamelib.Model.atom_iff
  Gamelib.Model.deadlocks_iff
  Gamelib.Lasso.strongFair_iff
  Gamelib.Chain.invariantLaw_iff
  Gamelib.Cover.validate_iff
  Gamelib.Cover.solve_iff
  Gamelib.Cover.exactFit_iff
