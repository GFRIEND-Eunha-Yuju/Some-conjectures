import PositiveRealizedRule
import PositivePatchGluing
open AlgebraicGeometry CategoryTheory
open NumberField OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {a k r n m l : ℕ}

def ConnectedTest (test : TargetRule) : TargetRule :=
  fun M _ α c r q => PatchTopology (α : ℂ) q ∧ PatchOverlap (α : ℂ) q ∧ test M α c r q

theorem connected_test_rule (test : TargetRule) : ConnectedRule (ConnectedTest test) := by
  intro M _ α c r q hc h X π _ _ e hq
  exact patches_connected hq h.1 h.2.1

theorem connected_test_task (test : TargetRule) :
    Can (RuleTask test ⟶ₑ RuleTask (RealizedRule (ConnectedTest test))) := by
  eff_intro htest
  eff_apply realized_rule_task
  unfold RuleTask at *
  eff_intro M _ hM α c hc r q
  unfold ConnectedTest
  eff_apply can_semi_and
  · eff
  eff_intro _
  eff_apply can_semi_and
  · eff
  eff_intro _
  eff_apply htest M α c hc r q <;> eff

theorem connected_test_sound (test : TargetRule) (h : SectionRule test) :
    RuleSound (RealizedRule (ConnectedTest test)) := by
  apply realized_rule_sound _ (connected_test_rule test)
  intro M _ α c r q hc ht
  exact h M α c r q hc ht.2.2

#print axioms connected_test_rule
#print axioms connected_test_task
#print axioms connected_test_sound
end
end Positive

