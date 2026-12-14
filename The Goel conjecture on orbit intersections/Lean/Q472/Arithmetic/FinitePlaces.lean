import Q472.Arithmetic.Places

/-!
# The actual prime weights and orders of a number field

For the finite place associated to a prime ideal, its absolute value
is an integral power of the absolute norm. The normalized prime weight
is the logarithm of that norm divided by the field degree.
-/

namespace Q472.Arithmetic.FinitePlaces

open NumberField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def norm (v : FinitePlace K) : ℝ :=
  (v.maximalIdeal.asIdeal.absNorm : ℝ)

theorem norm_gt (v : FinitePlace K) : 1 < norm v := by
  unfold norm
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

theorem power (v : FinitePlace K) (x : Kˣ) :
    ∃ z : ℤ, v (x : K) = norm v ^ z := by
  unfold norm
  rw [← FinitePlace.norm_embedding_eq v (x : K), FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _
      ((v.maximalIdeal.valuation K).ne_zero_iff.mpr (Units.ne_zero x))]
  push_cast
  exact ⟨_, rfl⟩

noncomputable def order (x : Kˣ) (v : FinitePlace K) : ℤ :=
  -(power v x).choose

theorem log_eq (x : Kˣ) (v : FinitePlace K) :
    Real.log (v (x : K)) = -(order x v : ℝ) * Real.log (norm v) := by
  rw [(power v x).choose_spec, Real.log_zpow, order, Int.cast_neg, neg_neg]

theorem order_mul (x y : Kˣ) (v : FinitePlace K) :
    order (x * y) v = order x v + order y v := by
  have hx : 0 < v (x : K) := FinitePlace.pos_iff.mpr (Units.ne_zero x)
  have hy : 0 < v (y : K) := FinitePlace.pos_iff.mpr (Units.ne_zero y)
  have h := log_eq (x * y) v
  rw [Units.val_mul, map_mul, Real.log_mul hx.ne' hy.ne', log_eq x v, log_eq y v] at h
  have hreal : (order (x * y) v : ℝ) = (order x v : ℝ) + (order y v : ℝ) := by
    apply mul_right_cancel₀ (Real.log_pos (norm_gt v)).ne'
    linarith only [h]
  exact_mod_cast hreal

private theorem finite_support (x : Kˣ) :
    (Function.mulSupport (fun v : FinitePlace K => v (x : K))).Finite :=
  FinitePlace.hasFiniteMulSupport (Units.ne_zero x)

noncomputable def support (x : Kˣ) : Finset (FinitePlace K) :=
  (finite_support x).toFinset

theorem mem_support (x : Kˣ) (v : FinitePlace K) :
    v ∈ support x ↔ v (x : K) ≠ 1 := by
  exact (finite_support x).mem_toFinset

theorem outside (x : Kˣ) (v : FinitePlace K) (hv : v ∉ support x) :
    order x v = 0 := by
  have he := not_ne_iff.mp (mt (mem_support x v).mpr hv)
  have h := log_eq x v
  rw [he, Real.log_one] at h
  have hz := (mul_eq_zero.mp h.symm).resolve_right (Real.log_pos (norm_gt v)).ne'
  exact_mod_cast neg_eq_zero.mp hz

theorem local_bound (x : Kˣ) (v : FinitePlace K) (hv : v ∈ support x) :
    Real.log (norm v) / (Module.finrank ℚ K : ℝ) ≤
      Real.log (v (x : K)) / (Module.finrank ℚ K : ℝ) ∨
    Real.log (norm v) / (Module.finrank ℚ K : ℝ) ≤
      Real.log (v ((x : K)⁻¹)) / (Module.finrank ℚ K : ℝ) := by
  have hne : order x v ≠ 0 := by
    intro h
    have hz : (power v x).choose = 0 := neg_eq_zero.mp h
    exact (mem_support x v).mp hv (by rw [(power v x).choose_spec, hz, zpow_zero])
  rw [map_inv₀, Real.log_inv, log_eq x v]
  have hpos := (Real.log_pos (norm_gt v)).le
  rcases lt_or_gt_of_ne hne with h | h
  · left
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    apply le_mul_of_one_le_left hpos
    have hi : (1 : ℤ) ≤ -order x v := by omega
    exact_mod_cast hi
  · right
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [neg_mul, neg_neg]
    apply le_mul_of_one_le_left hpos
    have hi : (1 : ℤ) ≤ order x v := by omega
    exact_mod_cast hi

noncomputable def standard (K : Type*) [Field K] [NumberField K] :
    Places K (FinitePlace K) where
  weight v := Real.log (norm v) / (Module.finrank ℚ K : ℝ)
  nonneg v := div_nonneg (Real.log_pos (norm_gt v)).le (Nat.cast_nonneg _)
  place v := ⟨v.val, v.isFinitePlace⟩
  inj := by
    intro v w h
    exact Subtype.ext (congrArg Subtype.val h)
  ord := order
  ord_mul := order_mul
  support := support
  outside := outside
  local_bound := local_bound

end Q472.Arithmetic.FinitePlaces
