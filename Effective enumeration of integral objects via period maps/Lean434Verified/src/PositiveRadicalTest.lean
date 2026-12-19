import PositiveSmoothTest
import PositiveInverseKernel

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open Q478.External MvPolynomial
open scoped Classical Relations
namespace Positive
noncomputable section
set_option maxHeartbeats 8600000
set_option synthInstance.maxSize 3400
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

@[effect] theorem can_inverse_radical :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT n : ℕ, INPUT I : Ideal (MvPolynomial (Fin n) M), INPUT i : Fin n,
      INPUT f : MvPolynomial (Option (Fin n)) M,
      getE (f ∈ (I.map (rename some) + Ideal.span {X (some i) * X none - 1}).radical)) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  letI : MvIdealDec.{0,0} := MvIdealDec.assemblyStep
  eff_intro M _ hM n I i f
  rw [Ideal.add_eq_sup]
  eff

theorem can_radical_test :
    Can (ALL (M : IntermediateField ℚ ℂ) [NumberField M], nfData M ⟶ₑ
      INPUT n : ℕ, INPUT l : List (MvPolynomial (Fin n) M), INPUT i : Fin n,
      INPUT f : MvPolynomial (Option (Fin n)) M,
      getE (f ∈ ((Ideal.span {p | p ∈ l}).map (rename some) +
        Ideal.span {X (some i) * X none - 1}).radical)) := by
  eff_intro M _ hM n l i f
  eff_apply can_inverse_radical M n (Ideal.span {p | p ∈ l}) i f
  all_goals eff

#print axioms can_inverse_radical
#print axioms can_radical_test
end
end Positive
