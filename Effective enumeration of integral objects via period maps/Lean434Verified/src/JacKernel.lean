import JacCriterion
import JacDual

namespace Bridge434.Jac

open MvPolynomial

variable {K L σ ι : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype σ] [DecidableEq σ]

theorem dual_vanishing_iff (g : ι → MvPolynomial σ K) (a w : σ → L) :
    (∀ i, aeval (dualPoint a w) (g i) = 0) ↔
      (∀ i, aeval a (g i) = 0) ∧ (gradientMatrix g a).mulVec w = 0 := by
  constructor
  · intro h
    constructor
    · intro i
      rw [← (aeval_dual a w (g i)).1, h i] <;> rfl
    · funext i
      change (∑ j, aeval a (pderiv j (g i)) * w j) = 0
      rw [← (aeval_dual a w (g i)).2, h i] <;> rfl
  · rintro ⟨ha, hw⟩ i
    apply TrivSqZeroExt.ext
    · exact (aeval_dual a w (g i)).1.trans (ha i)
    · exact (aeval_dual a w (g i)).2.trans (congrFun hw i)

end Bridge434.Jac
