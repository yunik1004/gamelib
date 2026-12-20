import Gamelib.Tactic.RuleSuite

namespace GamelibTest.VerifyRules
open Gamelib

def stock : RuleSuite String Nat := ⟨[("stock",⟨"reserve one item",fun n => n ≥ 1⟩)]⟩
def cap : RuleSuite String Nat := ⟨[("cap",⟨"at most five items",fun n => n ≤ 5⟩)]⟩
def shop := stock.combine cap

example (a b : Nat) (h : a < b) : a+1 ≤ b := by game_verify []
example (n : Nat) (h : n < 5) : shop.valid (n+1) := by game_verify [shop,stock,cap]
example : shop.audit [("min",1),("max",5)] = [] := by game_verify [shop,stock,cap]
run_cmd shop.guardCases [("min",1),("max",5)]
/-- error: case 'bonus' failed rule 'cap': at most five items -/
#guard_msgs in
run_cmd shop.guardCases [("min",1),("bonus",6)]
/-- error: game check has no cases -/
#guard_msgs in
run_cmd shop.guardCases ([] : List (String × Nat))

run_cmd do
  unless (← shop.guardAffected ⟨[],[]⟩ [("skip",6)]) == 0 do throwError "unexpected rule"
  unless (← shop.guardAffected ⟨[],[("stock",0)]⟩ [("large",6)]) == 1 do throwError "wrong count"
/-- error: game check has no rules -/
#guard_msgs in
run_cmd do
  discard <| (RuleSuite.mk ([] : List (String × Check Nat))).guardAffected ⟨[],[]⟩ [("case",0)]
/-- error: case 'large' failed rule 'cap': at most five items -/
#guard_msgs in
run_cmd do
  discard <| shop.guardAffected ⟨[],[("cap",0)]⟩ [("large",6)]

end GamelibTest.VerifyRules

namespace ReviewShop
open Lean Gamelib Gamelib.DesignDoc

def base := 4
def limit := base + 1
def cap : Tracked (Check Nat) := .of ⟨"above limit",fun n => n ≤ limit⟩
def stock : Tracked (Check Nat) := .of ⟨"out of stock",fun n => n > 0⟩
def generic (n : Nat) : Tracked (Check Nat) := .of ⟨"limit",fun x => x ≤ n⟩
def standard := 3
def sample : Tracked (List (String × Nat)) := .of [("mid",standard),("high",5)]
def failing : Tracked (List (String × Nat)) := .of [("high",5),("high",6)]
def review : Review Nat := ⟨[cap,stock],sample⟩
def bad : Review Nat := ⟨[cap,stock],failing⟩
def renamedRule : Review Nat := ⟨[.of ⟨"never",fun _ => false⟩ ``cap],sample⟩
def renamedCases : Review Nat := ⟨[cap],.of [("over",6)] ``sample⟩
def unrelated : Tracked Bool := .of false
def otherDomain : Tracked (Check Bool) := .of ⟨"enabled",id⟩
def otherCases : Tracked (List (String × Bool)) := .of [("on",true)]
inductive Mode where | openMenu
def menu : Tracked (Check Mode) := .of ⟨"menu",fun _ => true⟩
def modes : Tracked (List (String × Mode)) := .of [("start",.openMenu)]
def pairs : Tracked (Check (Nat × Bool)) := .of ⟨"pair",fun _ => true⟩
def pairCases : Tracked (List (String × (Nat × Bool))) := .of [("pair",(0,true))]

#guard review.suite.rules.map Prod.fst == ["ReviewShop.cap","ReviewShop.stock"]
#guard review.suite.audit failing.value == [("high","ReviewShop.cap","above limit")]

run_cmd do
  let env ← getEnv
  let scopes := [`ReviewShop]
  let baseline ← review.guardChanges scopes
  for altered in [renamedRule,renamedCases] do
    if (altered.suite.audit altered.cases.value).isEmpty then throwError "expected a failing sample"
    let .error (.invalidRoot _) := altered.snapshot env scopes
      | throwError "accepted another declaration's name on a different value"
  let disguised : Review Nat :=
    ⟨[.of cap.value ``otherDomain], .of sample.value ``otherCases⟩
  let .error (.invalidRoot _) := disguised.snapshot env scopes
    | throwError "accepted checks and cases from a different review domain"
  discard <| (Review.mk [menu] modes).guardChanges scopes
  discard <| (Review.mk [pairs] pairCases).guardChanges scopes
  for name in [``unrelated, ``otherDomain] do
    let wrong := {review with rules := [.of cap.value name]}
    let .error (.invalidRoot _) := wrong.snapshot env scopes
      | throwError "accepted a declaration with the wrong check type"
  let .error (.invalidRoot _) := ({review with cases := .of sample.value ``unrelated}).snapshot env scopes
    | throwError "accepted an unrelated case declaration"
  unless (← review.guardChanges scopes baseline) == baseline do throwError "unstable keys"
  let .error (.invalidRoot _) := ({review with rules := [generic 4]}).snapshot env scopes
    | throwError "parameter changes could bypass the review"
  let .error (.duplicate _) := ({review with rules := [cap,cap]}).snapshot env scopes
    | throwError "expected duplicate rule"
  let .error .noCases := ({review with cases := .of []}).snapshot env scopes
    | throwError "expected empty samples"
  let .error .noRules := ({review with rules := []}).snapshot env scopes
    | throwError "expected empty suite"
  let .error (.capture (.budget _)) := review.snapshot env scopes 3
    | throwError "expected closure cutoff"
  let .error (.capture (.outside _)) := review.snapshot env [`ReviewShop.cap]
    | throwError "expected scope error"
  let old (key : String) := baseline.map fun s =>
    if s.key == key then {s with revision := "last"} else s
  let .ok delta := diff (attach (old "ReviewShop.base")) (attach baseline)
    | throwError "expected comparison"
  unless (review.suite.affected delta).rules.map Prod.fst == ["ReviewShop.cap"] do
    throwError "unrelated rule scheduled"
  let .ok allRules := diff (attach (old "ReviewShop.standard")) (attach baseline)
    | throwError "expected sample change"
  unless (review.suite.affected allRules).rules.length == 2 do
    throwError "missing sample dependency"
  let .ok altered := bad.snapshot env scopes | throwError "expected alternate sample"
  let .ok changed := diff (attach baseline) (attach altered) | throwError "expected delta"
  unless (bad.suite.affected changed).rules.length == 2 do
    throwError "changing case definitions must rerun both rules"

/--
error: case 'high' at index 1 failed rule 'ReviewShop.cap': above limit
input: 6
review path: ReviewShop.cap -> ReviewShop.limit -> ReviewShop.base
-/
#guard_msgs in
run_cmd do
  let .ok current := bad.snapshot (← getEnv) [`ReviewShop] | throwError "trace"
  let old := current.map fun s =>
    if s.key == "ReviewShop.base" then {s with revision := "last"} else s
  discard <| bad.guardChanges [`ReviewShop] old toString

end ReviewShop

/-- error: invalid {...} notation, constructor for `Gamelib.DesignDoc.Tracked` is marked as private -/
#guard_msgs in
example : Gamelib.DesignDoc.Tracked (List (String × Nat)) :=
  {ReviewShop.sample with value := [("mid",0)]}

namespace GamelibTest.GuardSteps
open Gamelib

def use : Gamelib.System Nat Nat Unit :=
  ⟨2,fun n cost => if cost ≤ n then some ⟨n-cost,[]⟩ else none⟩

run_cmd use.guardSteps Change.state [⟨"over",3,none⟩,⟨"exact",2,some 0⟩]
/-- error: step 1 'repeat' expected acceptance with 0, got rejection -/
#guard_msgs in
run_cmd use.guardSteps Change.state [⟨"exact",2,some 0⟩,⟨"repeat",1,some 0⟩]
/-- error: step 0 'free' expected rejection, got acceptance with 2 -/
#guard_msgs in
run_cmd use.guardSteps Change.state [⟨"free",0,none⟩]
/-- error: scenario has no steps -/
#guard_msgs in
run_cmd use.guardSteps Change.state ([] : List (StepCheck String Nat Nat))

end GamelibTest.GuardSteps
