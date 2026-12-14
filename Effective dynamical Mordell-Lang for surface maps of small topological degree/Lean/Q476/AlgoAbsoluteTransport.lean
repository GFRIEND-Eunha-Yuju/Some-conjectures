import Q476.AlgoAbsoluteFinite
import Q476.AlgoAbsoluteInfinite
import Q476.GrowthIntegral

/-! The normalized height of a single element is independent of the
finite number field chosen to represent it. -/

namespace Q476.Algo.Absolute

open NumberField

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

theorem mulHeight_map (x : Fin 2 → K) (hx : x ≠ 0) :
    Height.mulHeight (fun i => algebraMap K E (x i)) =
      Height.mulHeight x ^ Module.finrank K E := by
  obtain ⟨y, hy, c, hc, scale⟩ := Growth.integral_coordinates x hx
  have base : (fun i => (y i : K)) ≠ 0 := by
    rw [scale]
    exact smul_ne_zero hc hx
  have lift : (fun i => algebraMap K E (y i : K)) =
      algebraMap K E c • (fun i => algebraMap K E (x i)) := by
    funext i
    have eq : (y i : K) = c * x i := congrFun scale i
    rw [eq, map_mul, Pi.smul_apply, smul_eq_mul]
  have nz : algebraMap K E c ≠ 0 :=
    (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hc
  have ext : (fun i => algebraMap K E (y i : K)) ≠ 0 := by
    intro zero
    apply base
    funext i
    exact (map_eq_zero_iff (algebraMap K E) (algebraMap K E).injective).mp (congrFun zero i)
  rw [← Height.mulHeight_smul_eq_mulHeight x hc, ← scale,
    ← Height.mulHeight_smul_eq_mulHeight (fun i => algebraMap K E (x i)) nz, ← lift,
    NumberField.mulHeight_eq ext, NumberField.mulHeight_eq base,
    infinite_prod_map (E := E) (fun i => (y i : K)),
    finitePlace_prod_map (E := E) hy, mul_pow]

theorem absolute_map (x : K) :
    Height.logHeight₁ (algebraMap K E x) / (Height.totalWeight E : ℝ) =
      Height.logHeight₁ x / (Height.totalWeight K : ℝ) := by
  have h := mulHeight_map (E := E) ![x, 1] (by simp)
  have pair : (fun i => algebraMap K E (![x, 1] i)) = ![algebraMap K E x, 1] := by
    funext i
    fin_cases i <;> simp
  rw [pair, ← Height.mulHeight₁_eq_mulHeight, ← Height.mulHeight₁_eq_mulHeight] at h
  have hk : (0 : ℝ) < Height.totalWeight K := by exact_mod_cast totalWeight_pos K
  have he : (0 : ℝ) < Height.totalWeight E := by exact_mod_cast totalWeight_pos E
  rw [Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁,
    h, Real.log_pow, div_eq_div_iff he.ne' hk.ne', totalWeight_eq_finrank,
    totalWeight_eq_finrank, ← Module.finrank_mul_finrank ℚ K E, Nat.cast_mul]
  ring

end Q476.Algo.Absolute
