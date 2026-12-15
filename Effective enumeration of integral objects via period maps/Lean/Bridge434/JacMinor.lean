import Mathlib

namespace Bridge434.Jac

noncomputable section

variable {K L ι σ r : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype r] [DecidableEq r] [DecidableEq σ]

def minorPoly (g : ι → MvPolynomial σ K) (a : r → ι) (b : r → σ) :
    MvPolynomial σ K :=
  (Matrix.of fun i j => MvPolynomial.pderiv (b j) (g (a i))).det

theorem aeval_minorPoly (g : ι → MvPolynomial σ K) (a : r → ι) (b : r → σ)
    (x : σ → L) :
    MvPolynomial.aeval x (minorPoly g a b) =
      (Matrix.of fun i j =>
        MvPolynomial.aeval x (MvPolynomial.pderiv (b j) (g (a i)))).det := by
  unfold minorPoly
  exact (MvPolynomial.aeval x).map_det _

end

end Bridge434.Jac
