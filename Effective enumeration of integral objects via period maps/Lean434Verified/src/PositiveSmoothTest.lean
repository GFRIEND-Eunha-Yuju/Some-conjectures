import GeneratePatch
import AlgebraicOracle
import OAI.NumberTheory.Transcendence.Eff.MvRelations
import OAI.NumberTheory.Transcendence.Eff.Galois

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Effective Q478.External Bridge434.Jac MvPolynomial
open scoped Classical Relations

namespace Positive
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def SmoothPatchTest {k : Type} [Field k] [NumberField k] (α : k) (c : Coeff) (q : EqPatch) : Prop :=
  Algebra.FormallySmooth k (MvPolynomial (Fin q.1) k ⧸
    (Ideal.map (specAt α q.1) (expandedIdeal q.1 c q)).radical)

def SmoothTest {k : Type} [Field k] [NumberField k] (α : k) (c : Coeff) (q : EqProjective) : Prop :=
  ∀ i : Fin q.1, SmoothPatchTest α c (q.chart i.val)

theorem semi_smooth_patch :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT α : M, INPUT c : Coeff, INPUT q : EqPatch, semi (SmoothPatchTest α c q)) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  letI : MvIdealDec.{0,0} := MvIdealDec.assemblyStep
  have hr := eff_iff_computable.mpr rationalSystem_primrec.to_comp
  eff_intro M _ hM α c q
  eff_have hi : getE (expandedIdeal q.1 c q)
  · eff_change getE (Ideal.span {p | p ∈ (rationalSystem (c,q)).2.map
      (decodePoly decodeRat (rationalSystem (c,q)).1)})
    eff
  unfold SmoothPatchTest specAt
  eff

theorem semi_smooth_test :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT α : M, INPUT c : Coeff, INPUT q : EqProjective, semi (SmoothTest α c q)) := by
  have hc := eff_iff_computable.mpr
    (EqProjective.primrec_chart.to_comp.comp
      (Computable.fst : Computable (Prod.fst : EqProjective × ℕ → EqProjective)) Computable.snd)
  eff_intro M _ hM α c q
  unfold SmoothTest
  eff_apply can_semi_forall_finite
  · eff
  eff_intro i
  eff_apply semi_smooth_patch M α c (q.chart i.val)
  all_goals first | eff | (eff_change getE ((fun t : EqProjective × ℕ => t.1.chart t.2) (q,i.val)); eff)

#print axioms semi_smooth_test
end
end Positive
