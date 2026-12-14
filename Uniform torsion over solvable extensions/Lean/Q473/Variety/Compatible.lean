import Q473.Variety.Exact
import Q473.Variety.Transition

noncomputable section
namespace Q473.Variety.AbelianVariety
open Q473.Main

variable {K : Type} [Field K] (A : AbelianVariety K)
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))

/-- All positive division levels use one fixed torus identification. -/
theorem divisionEquiv_transition {n m d : ℕ} (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (h : n ∣ m) (hmul : m = d * n)
    (x : ↥(division A.Points m)) (y : ↥(division A.Points n))
    (hy : d • x.val = y.val) (i : Fin (2 * A.dim)) :
    ZMod.castHom h (ZMod n) (A.divisionEquiv ι e m hm x i) =
      A.divisionEquiv ι e n hn y i := by
  have hc : (A.torusComparison ι e n hn y).val = d • (A.torusComparison ι e m hm x).val := by
    change e (A.toComplex ι y.val) = d • e (A.toComplex ι x.val)
    rw [← hy, map_nsmul, map_nsmul]
  exact (torusDivisionEquiv_transition hn hd hmul h hm
    (A.torusComparison ι e m hm x) (A.torusComparison ι e n hn y) hc i).symm

end Q473.Variety.AbelianVariety
