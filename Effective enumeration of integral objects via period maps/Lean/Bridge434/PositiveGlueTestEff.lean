import PositiveRadicalTest
import PositiveGluePolynomial

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open Q478.External MvPolynomial
open scoped Classical Relations
namespace Positive
noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

@[effect] theorem can_glue_polynomial :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT n r : ℕ, INPUT i : Fin n, INPUT m d : ℕ,
      INPUT B a b : Fin r → MvPolynomial (Fin n) M,
      getE (gluePolynomial i m d B a b)) := by
  letI := enum_algebraic
  unfold gluePolynomial
  eff

@[effect] theorem can_glue_test :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT n r : ℕ, INPUT I : Ideal (MvPolynomial (Fin n) M), INPUT m d : ℕ,
      INPUT B a : Fin r → MvPolynomial (Fin n) M,
      INPUT b : Fin n → Fin r → MvPolynomial (Fin n) M, getE (GlueTest I m d B a b)) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  letI : MvIdealDec.{0,0} := MvIdealDec.assemblyStep
  eff_intro M _ hM n r I m d B a b
  unfold GlueTest
  eff

def GlueExists {k σ : Type} [Field k] {r : ℕ} (I : Ideal (MvPolynomial σ k))
    (t : ℕ) (B : Fin r → MvPolynomial σ k) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ a b, GlueTest I m (t * m + 1) B a b

@[effect] theorem semi_glue_exists :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT n r : ℕ, INPUT I : Ideal (MvPolynomial (Fin n) M), INPUT t : ℕ,
      INPUT B : Fin r → MvPolynomial (Fin n) M, semi (GlueExists I t B)) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  eff_intro M _ hM n r I t B
  eff_have hp : enumerate (MvPolynomial (Fin n) M)
  · unfold MvPolynomial
    eff
  unfold GlueExists
  eff_apply can_semi_exists
  · eff
  eff_intro m
  eff_apply can_semi_and
  · eff
  eff_intro hm
  eff_apply can_semi_exists
  · eff
  eff_intro a
  eff_apply can_semi_exists
  · eff
  eff_intro b
  eff_apply can_semi_of_decide
  eff_apply can_glue_test M n r I m (t * m + 1) B a b
  all_goals eff

#print axioms can_glue_test
#print axioms semi_glue_exists
end
end Positive
