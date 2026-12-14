import Q476.CurveUnified
import Q476.CurveGenericElliptic

namespace Q476.CurveUnified

open Q476.Algo Q476.CurveBranchSearch Q476.CurveGenericValues Q476.CurveTail
open Filter AlgebraicCurve

universe u

variable {L : Type u} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] {d : ℕ}

theorem complete (code : L → ℕ) (error : WeierstrassCurve L → ℕ)
    (accurate : CurveEllipticEscape.Accurate code error)
    (expanding : Verifier L d) (proper : OnProperEmbeddings expanding) :
    CompleteOnCurves (verifier code error accurate expanding) := by
  intro C H charts j r surface g
  refine complete_of_field _ g ?_
  intro F hField hAlg hCurve hEss a E σ gen coords pull
  by_cases onto : Function.Surjective σ
  · let e := AlgEquiv.ofBijective σ ⟨σ.injective, onto⟩
    have compat := compatible_of_pull g E e pull
    apply Verifier.left
    by_cases genus : genusFF L F = 1
    · exact Verifier.right _ _
        (CurveGenericValues.elliptic code error accurate g E e compat genus a gen coords)
    · exact Verifier.left _ _ (linear_complete g E e compat genus a gen coords)
  · exact Verifier.right _ _
      (proper C H charts j r surface g F a E σ onto gen coords pull)

end Q476.CurveUnified
