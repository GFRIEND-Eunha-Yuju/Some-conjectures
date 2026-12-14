import Q473.Height.Assembly
import Q473.HeightBridge.Peaks

open Filter

namespace Q473.Height

variable {k V A I D : Type*} [Field k]

/-- The penalty vanishes exactly as required on a tuple of local units. -/
noncomputable def unitPenalty (v : AbsoluteValue k ℝ) (step : ℝ) (t : I → k) : ℝ := by
  classical
  exact if ∀ j, v (t j) = 1 then 0 else step

theorem unitPenalty_of_units (v : AbsoluteValue k ℝ) (step : ℝ) (t : I → k)
    (h : ∀ j, v (t j) = 1) : unitPenalty v step t = 0 := by
  unfold unitPenalty
  exact if_pos h

/-- A common finite support works for both homogeneous coordinate systems
and all choices of chart, including choices that vary with the place. -/
theorem exists_height_support [Finite A] [Finite I] [Fintype D] [Nonempty D]
    (v : V → AbsoluteValue k ℝ)
    (hunit : ∀ x : k, x ≠ 0 → ∀ᶠ w in cofinite, v w x = 1)
    (x y : D → k) (J : A → k) (f : A → I → k) (step : V → ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hJ : ∀ a, J a ≠ 0) (hf : ∀ a j, f a j ≠ 0) :
    ∃ S : Finset V, ∀ w, w ∉ S →
      Real.log (peak (v w) x) = 0 ∧ Real.log (peak (v w) y) = 0 ∧
      ∀ a, Real.log (v w (J a)) - unitPenalty (v w) (step w) (f a) = 0 := by
  classical
  have hJac : ∀ᶠ w in cofinite, ∀ a, v w (J a) = 1 :=
    eventually_all.mpr fun a => hunit (J a) (hJ a)
  have htuples : ∀ᶠ w in cofinite, ∀ a j, v w (f a j) = 1 :=
    eventually_all.mpr fun a => eventually_all.mpr fun j => hunit (f a j) (hf a j)
  have h : ∀ᶠ w in cofinite,
      Real.log (peak (v w) x) = 0 ∧ Real.log (peak (v w) y) = 0 ∧
      ∀ a, Real.log (v w (J a)) - unitPenalty (v w) (step w) (f a) = 0 := by
    filter_upwards [eventually_peak_eq_one v hunit hx, eventually_peak_eq_one v hunit hy,
      hJac, htuples] with w hwx hwy hwJ hwf
    rw [hwx, hwy, Real.log_one]
    refine ⟨rfl, rfl, fun a => ?_⟩
    rw [hwJ a, Real.log_one, unitPenalty_of_units _ _ _ (hwf a), sub_zero]
  have hs := eventually_cofinite.mp h
  refine ⟨hs.toFinset, fun w hw => ?_⟩
  by_contra hbad
  exact hw (hs.mem_toFinset.mpr hbad)

end Q473.Height
