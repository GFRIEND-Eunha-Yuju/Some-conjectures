import Q473.Variety.Exact
import Q473.Variety.MatrixTorus

noncomputable section
namespace Q473.Variety.AbelianVariety
open Q473.Main

variable {K : Type} [Field K] (A : AbelianVariety K)
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))

/-- The same integral matrix on the real torus induces its reduction
on geometric n-torsion in the coordinates fixed by the uniformisation. -/
theorem divisionEquiv_matrix (M : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ)
    (n : ℕ) (hn : 0 < n) (x y : ↥(division A.Points n))
    (hy : ∀ i, e (A.toComplex ι y.val) i = ∑ j, M i j • e (A.toComplex ι x.val) j) :
    (M.map (Int.castRingHom (ZMod n))).mulVec (A.divisionEquiv ι e n hn x) =
      A.divisionEquiv ι e n hn y := by
  funext i
  exact (torusDivisionEquiv_mulVec_apply hn M (A.torusComparison ι e n hn x)
    (A.torusComparison ι e n hn y) hy i).symm

end Q473.Variety.AbelianVariety
