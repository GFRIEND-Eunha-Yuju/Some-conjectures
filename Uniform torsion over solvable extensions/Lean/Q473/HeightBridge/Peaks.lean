import Q473.Height.Assembly

/-! Local maxima of projective coordinates and their finite support. -/

open Filter

namespace Q473.Height

variable {k D V : Type*} [Field k] [Fintype D] [Nonempty D]

/-- The maximum absolute value of the entries of a vector. -/
noncomputable def peak (v : AbsoluteValue k ℝ) (x : D → k) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => v (x j))

theorem le_peak (v : AbsoluteValue k ℝ) (x : D → k) (j : D) :
    v (x j) ≤ peak v x :=
  Finset.le_sup' (fun i => v (x i)) (Finset.mem_univ j)

theorem peak_le (v : AbsoluteValue k ℝ) (x : D → k) {B : ℝ}
    (h : ∀ j, v (x j) ≤ B) : peak v x ≤ B :=
  Finset.sup'_le Finset.univ_nonempty (fun j => v (x j)) (fun j _ => h j)

theorem peak_attained (v : AbsoluteValue k ℝ) (x : D → k) :
    ∃ j, peak v x = v (x j) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => v (x j))
  exact ⟨j, hj⟩

theorem peak_nonneg (v : AbsoluteValue k ℝ) (x : D → k) : 0 ≤ peak v x := by
  obtain ⟨j, hj⟩ := peak_attained v x
  exact (v.nonneg (x j)).trans hj.ge

theorem peak_pos (v : AbsoluteValue k ℝ) {x : D → k} (hx : x ≠ 0) :
    0 < peak v x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact (v.pos_iff.mpr hj).trans_le (le_peak v x j)

theorem peak_mul (v : AbsoluteValue k ℝ) (c : k) (x : D → k) :
    peak v (fun j => c * x j) = v c * peak v x := by
  apply le_antisymm
  · apply peak_le
    intro j
    rw [map_mul]
    exact mul_le_mul_of_nonneg_left (le_peak v x j) (v.nonneg c)
  · obtain ⟨j, hj⟩ := peak_attained v x
    rw [hj, ← map_mul]
    exact le_peak v (fun i => c * x i) j

theorem peak_smul (v : AbsoluteValue k ℝ) (c : k) (x : D → k) :
    peak v (c • x) = v c * peak v x :=
  peak_mul v c x

/-- A nonzero coordinate gives the lower bound at almost every place.
Zero coordinates are allowed and never contribute to the upper bound. -/
theorem eventually_peak_eq_one (v : V → AbsoluteValue k ℝ)
    (h : ∀ c : k, c ≠ 0 → ∀ᶠ w in cofinite, v w c = 1)
    {x : D → k} (hx : x ≠ 0) :
    ∀ᶠ w in cofinite, peak (v w) x = 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have upper : ∀ᶠ w in cofinite, ∀ i, v w (x i) ≤ 1 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : x i = 0
    · exact Eventually.of_forall fun w => by rw [hi, map_zero]; exact zero_le_one
    · exact (h (x i) hi).mono fun _ hw => hw.le
  filter_upwards [upper, h (x j) hj] with w hw hwj
  exact le_antisymm (peak_le (v w) x hw) (hwj.ge.trans (le_peak (v w) x j))

end Q473.Height
