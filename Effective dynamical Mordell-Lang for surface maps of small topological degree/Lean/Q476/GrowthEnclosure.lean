import Mathlib
import Q476.GrowthIntegral
import Q476.GrowthAbsolute
import Q476.AlgoPlaces
import Q476.AlgoDyadic

/-! From integral representatives to integer tests for projective heights. -/

namespace Q476.Growth

open NumberField Algo

variable {J K : Type*} [Field K] [NumberField K] [Finite J] {d : ℕ}

/-- An integral representative exists for every projective point. -/
theorem projective_integral_rep (P : Projectivization K (J → K)) :
    ∃ y : J → 𝓞 K, y ≠ 0 ∧ ∃ c : K, c ≠ 0 ∧
      (fun j => (y j : K)) = c • P.rep :=
  integral_coordinates P.rep P.rep_ne_zero

theorem projective_height_enclosure (P : Projectivization K (J → K))
    (y : J → 𝓞 K) (hy : y ≠ 0) (c : K) (hc : c ≠ 0)
    (scale : (fun j => (y j : K)) = c • P.rep)
    (coordinates : List J) (cover : ∀ j, j ∈ coordinates)
    (e : Fin d ≃ (K →+* ℂ)) (sizes : Fin d → J → RatInterval)
    (bounds : ∀ i j, (sizes i j).Encloses ‖e i (y j : K)‖)
    (N : ℕ) (normEq : N = (Ideal.span (Set.range y)).absNorm) :
    (heightInterval coordinates sizes (N : ℚ)⁻¹).Encloses
      (Real.exp ((Module.finrank ℚ K : ℝ) * absoluteHeight P)) := by
  have absolute : absoluteHeight P = GeomPlaces.normalizedHeight P.rep := by
    exact (congrArg absoluteHeight P.mk_rep).symm.trans (absoluteHeight_mk P.rep_ne_zero)
  rw [absolute]
  exact heightInterval_integral_encloses P.rep P.rep_ne_zero y hy c hc scale
    coordinates cover e sizes bounds N normEq

theorem projective_dyadic_bounds (P : Projectivization K (J → K))
    (interval : RatInterval)
    (bounds : interval.Encloses (Real.exp ((Module.finrank ℚ K : ℝ) * absoluteHeight P)))
    (halt : ∃ n, interval.upper n ≤ 2 * interval.lower n) :
    (Module.finrank ℚ K : ℝ) * absoluteHeight P ≤
      (dyadic (interval.explicit halt) : ℝ) * Real.log 2 ∧
    (dyadic (interval.explicit halt) : ℝ) * Real.log 2 ≤
      (Module.finrank ℚ K : ℝ) * absoluteHeight P + 2 := by
  have large : 1 ≤ Real.exp ((Module.finrank ℚ K : ℝ) * absoluteHeight P) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) (absoluteHeight_nonneg P))
  obtain ⟨hu, hlo, hhi⟩ := interval.explicit_spec halt bounds large
  exact dyadic_scaled_bounds _ _ _ hu (absoluteHeight_nonneg P) hlo hhi

theorem projective_interval_halts (P : Projectivization K (J → K))
    (interval : RatInterval)
    (bounds : interval.Encloses (Real.exp ((Module.finrank ℚ K : ℝ) * absoluteHeight P))) :
    ∃ n, interval.upper n ≤ 2 * interval.lower n :=
  bounds.halting (Real.one_le_exp_iff.mpr
    (mul_nonneg (Nat.cast_nonneg _) (absoluteHeight_nonneg P)))

end Q476.Growth
