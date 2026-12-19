import PositiveSmoothComplete
import PositiveDimensionTest
import PositiveFieldSearch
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

def GeometricRule (test : TargetRule) : TargetRule :=
  fun M _ α c r q => q.1 = r ∧ SmoothTest α c q ∧ dimensionTest c q ∧ test M α c r q

theorem geometric_rule_task (test : TargetRule) :
    Can (RuleTask test ⟶ₑ RuleTask (GeometricRule test)) := by
  unfold RuleTask
  eff_intro ht M _ hM α c hc r q
  unfold GeometricRule
  eff_apply can_semi_and
  · eff
  eff_intro _
  eff_apply can_semi_and
  · eff_apply semi_smooth_test M α c q <;> eff
  eff_intro _
  eff_apply can_semi_and
  · eff
  eff_intro _
  eff_apply ht M α c hc r q <;> eff

def HasSection {M : IntermediateField ℚ ℂ} {X : Scheme.{0}} (π : X ⟶ Sp M)
    [Smooth π] [IsIntegral X] : Prop :=
  ∃ (H : X.Line) (_ : H.IsAmple) (m : ℕ) (_ : 0 < m)
    (s : Γ(Geometry.Bridge.sheaf (Geometry.canonical π ^ m / H), ⊤)), s ≠ 0

theorem geometric_rule_sound (test : TargetRule)
    (realize : ∀ (M : IntermediateField ℚ ℂ) [NumberField M] (α : M) (c : Coeff)
      (r : ℕ) (q : EqProjective), c.Represents α → test M α c r q →
      ∃ (X : Scheme.{0}) (π : X ⟶ Sp M) (_ : IsProper π) (_ : AlgebraicGeometry.IsReduced X)
        (e : ProjectiveEmbedding π), q.Encodes α e)
    (integral : ∀ (M : IntermediateField ℚ ℂ) [NumberField M] (α : M) (c : Coeff)
      (r : ℕ) (q : EqProjective), c.Represents α → test M α c r q →
      ∀ (X : Scheme.{0}) (π : X ⟶ Sp M) [IsProper π] [Smooth π]
        (e : ProjectiveEmbedding π), q.Encodes α e → IsIntegral X)
    (sectionTest : ∀ (M : IntermediateField ℚ ℂ) [NumberField M] (α : M) (c : Coeff)
      (r : ℕ) (q : EqProjective), c.Represents α → test M α c r q →
      ∀ (X : Scheme.{0}) (π : X ⟶ Sp M) [IsProper π] [Smooth π] [IsIntegral X]
        (e : ProjectiveEmbedding π), q.Encodes α e → 0 < topologicalKrullDim X → HasSection π) :
    RuleSound (GeometricRule test) := by
  rintro M _ α c r q hc ⟨hr,hs,hd,ht⟩
  obtain ⟨X,π,hp,hred,e,hq⟩ := realize M α c r q hc ht
  letI : Smooth π := smooth_of_test hc hq hs
  letI : IsIntegral X := integral M α c r q hc ht X π e hq
  have hdim := (dimensionTest_iff hc hq).mp hd
  obtain ⟨H,ha,m,hm,s,hn⟩ := sectionTest M α c r q hc ht X π e hq hdim
  exact ⟨X,π,hp,inferInstance,inferInstance,H,ha,m,hm,s,hn,e,hq.1.symm.trans hr,hc,hq,hdim⟩

#print axioms geometric_rule_task
#print axioms geometric_rule_sound
end
end Positive
