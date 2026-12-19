import PositiveTargetConditions
import PositiveRealization
import PositiveHomogeneousTest
import PositiveIntegral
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

def RealizedRule (test : TargetRule) : TargetRule :=
  GeometricRule (fun M _ α c r q => HomogeneousTest α q ∧ test M α c r q)

theorem realized_rule_task (test : TargetRule) :
    Can (RuleTask test ⟶ₑ RuleTask (RealizedRule test)) := by
  eff_intro htest
  unfold RealizedRule
  eff_apply geometric_rule_task
  unfold RuleTask at *
  eff_intro M _ hM α c hc r q
  eff_apply can_semi_and
  · eff
  eff_intro _
  eff_apply htest M α c hc r q <;> eff

def ConnectedRule (test : TargetRule) : Prop :=
  ∀ (M : IntermediateField ℚ ℂ) [NumberField M] (α : M) (c : Coeff)
    (r : ℕ) (q : EqProjective), c.Represents α → test M α c r q →
    ∀ (X : Scheme.{0}) (π : X ⟶ Sp M) [IsProper π] [Smooth π]
      (e : ProjectiveEmbedding π), q.Encodes α e → ConnectedSpace X

def SectionRule (test : TargetRule) : Prop :=
  ∀ (M : IntermediateField ℚ ℂ) [NumberField M] (α : M) (c : Coeff)
    (r : ℕ) (q : EqProjective), c.Represents α → test M α c r q →
    ∀ (X : Scheme.{0}) (π : X ⟶ Sp M) [IsProper π] [Smooth π] [IsIntegral X]
      (e : ProjectiveEmbedding π), q.Encodes α e → 0 < topologicalKrullDim X → HasSection π

theorem realized_rule_sound (test : TargetRule) (conn : ConnectedRule test)
    (sect : SectionRule test) : RuleSound (RealizedRule test) := by
  apply geometric_rule_sound
  · exact fun M _ α c r q hc h => realize_equations α q h.1
  · intro M _ α c r q hc h X π _ _ e hq
    letI := conn M α c r q hc h.2 X π e hq
    exact integral_of_connected π
  · intro M _ α c r q hc h X π _ _ _ e hq hd
    exact sect M α c r q hc h.2 X π e hq hd

theorem realized_rule_complete {test : TargetRule}
    {M : IntermediateField ℚ ℂ} [NumberField M] {α : M} {c : Coeff} {q : EqProjective}
    {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp M} [Smooth π] {e : ProjectiveEmbedding π}
    (hc : c.Represents α) (hq : q.Encodes α e) (hd : 0 < topologicalKrullDim X)
    (ht : test M α c e.n q) : RealizedRule test M α c e.n q := by
  refine ⟨hq.1, smooth_test_of_smooth hc hq inferInstance, (dimensionTest_iff hc hq).mpr hd, ?_,ht⟩
  unfold HomogeneousTest
  rw [hq.1]
  exact hq.2.choose

#print axioms realized_rule_task
#print axioms realized_rule_sound
#print axioms realized_rule_complete
end
end Positive
