import Mathlib
import AlgebraicOracle

open NumberField OAI.NumberTheory.Transcendence
open scoped TensorProduct
namespace Positive

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1800

variable {K : IntermediateField ℚ ℂ} [NumberField K] {U : Type} [CommRing U]
  [Algebra (𝓞 K) U] {k r : ℕ}

theorem tensor_finite (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r)) :
    Algebra.FiniteType qbar (qbar ⊗[ℤ] U) := by
  have h : Algebra.FiniteType (𝓞 K) U :=
    Algebra.FiniteType.of_surjective (MvPolynomial.aeval Q.val) Q.aeval_val_surjective
  letI : Algebra.FiniteType ℤ U := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType ℤ (𝓞 K)) h
  infer_instance

theorem tensor_noetherian (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r)) :
    IsNoetherianRing (qbar ⊗[ℤ] U) := by
  letI := tensor_finite Q
  exact Algebra.FiniteType.isNoetherianRing qbar _

#print axioms tensor_finite
#print axioms tensor_noetherian
end Positive
