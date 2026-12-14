import Mathlib
import Q476.AlgoProjective
import Q476.GrowthIdealData
import Q476.GrowthComplex

/-! Projective height input from integral basis changes and rational
    approximations to the real and imaginary parts of the conjugates. -/

namespace Q476.Growth

open NumberField Algo

structure CoordinateData (K : Type*) [Field K] [NumberField K] (d : ℕ) where
  rank : ℕ
  rank_eq : rank = Module.finrank ℚ K
  matrix : NormalPoint K d → Matrix (Fin rank) (Fin rank) ℤ
  realPart : NormalPoint K d → Fin rank → Fin d → RatInterval
  imagPart : NormalPoint K d → Fin rank → Fin d → RatInterval
  valid : ∀ p : NormalPoint K d, ∃ (e : Fin rank ≃ (K →+* ℂ)) (y : Fin d → 𝓞 K) (c : K),
    y ≠ 0 ∧ c ≠ 0 ∧ (fun j => (y j : K)) = c • p.val ∧ IdealMatrix y (matrix p) ∧
    ∀ i j, (realPart p i j).Encloses (e i (y j : K)).re ∧
      (imagPart p i j).Encloses (e i (y j : K)).im

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

def CoordinateData.input (data : CoordinateData K d)
    (P : NormalPoint K d) (charts : List (Fin d → PolyExpr (Fin d) K))
    (homogeneous : ∀ chart ∈ charts, ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n)
    (target : List (PolyExpr (Fin d) K)) (projected : List (List (PolyExpr (Fin d) K)))
    (b degree tripleCoeff pairCoeff : ℕ)
    (hb : 1 ≤ b) (triplePos : 0 < tripleCoeff) (pairPos : 0 < pairCoeff) :
    ProjectiveInput K d where
  P := P
  charts := charts
  homogeneous := homogeneous
  target := target
  projected := projected
  rank := data.rank
  rank_eq := data.rank_eq
  sizes := fun p i j => complexSize (data.realPart p i j) (data.imagPart p i j)
  norm := fun p => normFromMatrix (data.matrix p)
  correct := by
    intro p
    obtain ⟨e, y, c, hy, hc, scale, mat, bounds⟩ := data.valid p
    refine ⟨e, y, c, hy, hc, scale, ?_, normFromMatrix_eq mat⟩
    intro i j
    exact complexSize_encloses (z := e i (y j : K)) (bounds i j).1 (bounds i j).2
  b := b
  degree := degree
  tripleCoeff := tripleCoeff
  pairCoeff := pairCoeff
  hb := hb
  triplePos := triplePos
  pairPos := pairPos

end Q476.Growth
