import Q473.Height.Sums

/-! Growth of a rational function expressed as the quotient of two
homogeneous forms of the same degree. P and Q denote local absolute values.
The numerator may vanish. -/

namespace Q473.Height

theorem log_max_quotient (P Q : ℝ) (hQ : 0 < Q) :
    Real.log (max P Q) = Real.log Q + Real.log (max 1 (P / Q)) := by
  rcases le_total P Q with h | h
  · have hu : P / Q ≤ 1 := (div_le_iff₀ hQ).mpr (by rwa [one_mul])
    rw [max_eq_right h, max_eq_left hu, Real.log_one, add_zero]
  · have hu : 1 ≤ P / Q := (le_div_iff₀ hQ).mpr (by rwa [one_mul])
    rw [max_eq_left h, max_eq_right hu, Real.log_div (hQ.trans_le h).ne' hQ.ne']
    ring

variable {V : Type*}

/-- The estimate for a single point. S need only support the denominator
and the projective coordinate norm. The estimate itself controls the
numerator outside S ∪ B. -/
theorem rational_height_le (S B : Finset V) (w P Q X C : V → ℝ) (d : ℕ)
    (hw : ∀ v, 0 ≤ w v) (hC : ∀ v, 1 ≤ C v)
    (hgood : ∀ v, v ∉ B → C v = 1)
    (hQ : ∀ v, 0 < Q v) (hX : ∀ v, 0 < X v)
    (hbound : ∀ v, max (P v) (Q v) ≤ C v * X v ^ d)
    (hsupport : ∀ v, v ∉ S → Q v = 1 ∧ X v = 1)
    (hproduct : (∑ᶠ v, w v * Real.log (Q v)) = 0) :
    (∑ᶠ v, w v * Real.log (max 1 (P v / Q v))) ≤
      (d : ℝ) * (∑ᶠ v, w v * Real.log (X v)) + ∑ v ∈ B, w v * Real.log (C v) := by
  classical
  have hmax (v : V) (hv : v ∉ S ∪ B) : Real.log (max (P v) (Q v)) = 0 := by
    obtain ⟨hq, hx⟩ := hsupport v (fun h => hv (Finset.mem_union.mpr (.inl h)))
    have hc := hgood v (fun h => hv (Finset.mem_union.mpr (.inr h)))
    have hm := hbound v
    rw [hc, hx, one_pow, one_mul] at hm
    have he : max (P v) (Q v) = 1 :=
      le_antisymm hm (hq.symm.le.trans (le_max_right _ _))
    rw [he, Real.log_one]
  have hquot (v : V) (hv : v ∉ S ∪ B) : Real.log (max 1 (P v / Q v)) = 0 := by
    have hq := (hsupport v (fun h => hv (Finset.mem_union.mpr (.inl h)))).1
    have h := log_max_quotient (P v) (Q v) (hQ v)
    rw [hmax v hv, hq, Real.log_one, zero_add] at h
    rw [hq]
    exact h.symm
  rw [← weighted_finsum_scale (S ∪ B) (S ∪ B) w
    (fun v => Real.log (max (P v) (Q v))) (fun v => Real.log (max 1 (P v / Q v)))
    (fun v => Real.log (Q v)) hmax hquot
    (fun v => log_max_quotient (P v) (Q v) (hQ v)) hproduct]
  refine weighted_finsum_le (S ∪ B) B w (fun v => Real.log (max (P v) (Q v)))
    (fun v => Real.log (X v)) (fun v => Real.log (C v)) d hw
    (fun v => Real.log_nonneg (hC v)) ?_ hmax ?_ ?_
  · intro v hv
    rw [hgood v hv, Real.log_one]
  · intro v hv
    rw [(hsupport v (fun h => hv (Finset.mem_union.mpr (.inl h)))).2, Real.log_one]
  · intro v _
    have hc : 0 < C v := lt_of_lt_of_le zero_lt_one (hC v)
    have hm : 0 < max (P v) (Q v) := (hQ v).trans_le (le_max_right _ _)
    calc
      _ ≤ Real.log (C v * X v ^ d) := Real.log_le_log hm (hbound v)
      _ = _ := by rw [Real.log_mul hc.ne' (pow_pos (hX v) d).ne', Real.log_pow, add_comm]

variable {Point FunctionField : Type*}

/-- The degree and coefficient bounds belong to one fixed function.
Only the finite support and the evaluations depend on the point. -/
structure HomogeneousHeightData (w : V → ℝ) (projectiveLog : Point → V → ℝ)
    (valueHeight : Point → ℝ) (good : Point → Prop) where
  degree : ℕ
  bad : Finset V
  bound : V → ℝ
  one_le : ∀ v, 1 ≤ bound v
  good_bound : ∀ v, v ∉ bad → bound v = 1
  presentation : ∀ p, good p → ∃ (S : Finset V) (P Q X : V → ℝ),
    (∀ v, 0 < Q v) ∧ (∀ v, 0 < X v) ∧
    (∀ v, max (P v) (Q v) ≤ bound v * X v ^ degree) ∧
    (∀ v, v ∉ S → Q v = 1 ∧ X v = 1) ∧
    (∑ᶠ v, w v * Real.log (Q v)) = 0 ∧
    (∀ v, projectiveLog p v = Real.log (X v)) ∧
    valueHeight p = ∑ᶠ v, w v * Real.log (max 1 (P v / Q v))

/-- Growth in the form needed by the fixed-field Jacobian argument. -/
theorem rational_height_growth (w : V → ℝ) (projectiveLog : Point → V → ℝ)
    (valueHeight : FunctionField → Point → ℝ) (good : FunctionField → Point → Prop)
    (hw : ∀ v, 0 ≤ w v)
    (data : ∀ x, HomogeneousHeightData w projectiveLog (valueHeight x) (good x)) :
    ∀ x, ∃ degree error : ℝ, ∀ p, good x p →
      valueHeight x p ≤ degree * (∑ᶠ v, w v * projectiveLog p v) + error := by
  intro x
  refine ⟨(data x).degree, ∑ v ∈ (data x).bad, w v * Real.log ((data x).bound v), ?_⟩
  intro p hp
  obtain ⟨S, P, Q, X, hQ, hX, hbound, hs, hprod, hlog, hval⟩ :=
    (data x).presentation p hp
  rw [hval, funext hlog]
  exact rational_height_le S (data x).bad w P Q X (data x).bound (data x).degree
    hw (data x).one_le (data x).good_bound hQ hX hbound hs hprod

end Q473.Height
