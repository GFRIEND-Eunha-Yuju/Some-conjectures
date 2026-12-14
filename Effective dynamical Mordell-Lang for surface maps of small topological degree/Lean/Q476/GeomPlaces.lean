import Mathlib

/-!
# Q476, §2. Summation of the local logarithmic estimates

The chosen polynomial vector must be the same at all places. Its height
identity is supplied by projective proportionality. Infinite places carry
their multiplicities, and the contribution of finite places has no error.
-/

namespace Q476.GeomPlaces

open NumberField

variable {V I : Type*}

/-- Sum a local logarithmic bound over any finite collection of places. -/
theorem weighted_local_bound
    (places : Finset V) (factors : Finset I) (weight : V → ℝ)
    (c : I → ℝ) (x : I → V → ℝ) (y F : V → ℝ) (m error : ℝ)
    (hw : ∀ v ∈ places, 0 ≤ weight v)
    (hb : ∀ v ∈ places,
      F v ≤ m * (∑ i ∈ factors, c i * x i v) + m * y v + error) :
    ∑ v ∈ places, weight v * F v ≤
      m * (∑ i ∈ factors, c i * (∑ v ∈ places, weight v * x i v)) +
      m * (∑ v ∈ places, weight v * y v) + (∑ v ∈ places, weight v) * error := by
  calc
    _ ≤ ∑ v ∈ places, weight v *
        (m * (∑ i ∈ factors, c i * x i v) + m * y v + error) :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hb v hv) (hw v hv)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := places) (t := factors)]
      apply congrArg (· + ∑ v ∈ places, weight v * error)
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro v _
        ring
      · apply Finset.sum_congr rfl
        intro v _
        ring

/-- Remove the extra degree in the negative factor and divide by the
positive tensor power. The error does not depend on the chosen vector. -/
theorem cancel_power {m e : ℕ} (hm : 0 < m)
    {sumHeight yHeight imageHeight error : ℝ}
    (hpower : imageHeight = ((m * (e + 1) : ℕ) : ℝ) * yHeight)
    (hbound : imageHeight ≤ m * sumHeight + m * yHeight + error) :
    (e : ℝ) * yHeight ≤ sumHeight + error / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [hpower, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hbound
  apply (mul_le_mul_iff_right₀ hm').mp
  rw [mul_add, mul_div_cancel₀ _ hm'.ne']
  linarith only [hbound]

variable {K J : Type*} [Field K] [NumberField K] [Finite J]

/-- The finite places where the coordinate maximum differs from one. -/
noncomputable def finiteSupport (x : J → K) : Set (FinitePlace K) :=
  Function.mulSupport (fun v : FinitePlace K => ⨆ j, v (x j))

theorem finiteSupport_finite {x : J → K} (hx : x ≠ 0) : (finiteSupport x).Finite := by
  classical
  haveI : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr (Function.ne_iff.mp hx)
  change Function.HasFiniteMulSupport (fun v : FinitePlace K => ⨆ j, v (x j))
  simp_rw [Finite.iSup_eq_iSup_subtype hx]
  exact Function.HasFiniteMulSupport.iSup
    (f := fun j : {j // x j ≠ 0} => fun v : FinitePlace K => v (x j))
    (fun j => FinitePlace.hasFiniteMulSupport j.property)

/-- An exact finite sum formula for the relative logarithmic height. -/
theorem logHeight_eq_sums {x : J → K} (hx : x ≠ 0)
    {places : Finset (FinitePlace K)} (hs : finiteSupport x ⊆ ↑places) :
    Height.logHeight x =
      (∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (⨆ j, v (x j))) +
      ∑ v ∈ places, Real.log (⨆ j, v (x j)) := by
  have hp := Height.mulHeight_ne_zero x
  rw [NumberField.mulHeight_eq hx, finprod_eq_prod_of_mulSupport_subset _ hs] at hp
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx,
    finprod_eq_prod_of_mulSupport_subset _ hs,
    Real.log_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp),
    Real.log_prod (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hp)),
    Real.log_prod (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hp))]
  simp only [Real.log_pow]

variable [Fintype I] {D : I → Type*} [∀ i, Finite (D i)]


/-- Collect local estimates for a single polynomial vector. -/
theorem logHeight_bound
    (x : ∀ i, D i → K) (y F : J → K) (c : I → ℝ) (m error : ℝ)
    (hx : ∀ i, x i ≠ 0) (hy : y ≠ 0) (hF : F ≠ 0)
    (hinf : ∀ v : InfinitePlace K,
      Real.log (⨆ j, v (F j)) ≤
        m * (∑ i, c i * Real.log (⨆ j, v (x i j))) +
        m * Real.log (⨆ j, v (y j)) + error)
    (hfin : ∀ v : FinitePlace K,
      Real.log (⨆ j, v (F j)) ≤
        m * (∑ i, c i * Real.log (⨆ j, v (x i j))) +
        m * Real.log (⨆ j, v (y j))) :
    Height.logHeight F ≤ m * (∑ i, c i * Height.logHeight (x i)) +
      m * Height.logHeight y + (Height.totalWeight K : ℝ) * error := by
  classical
  have hs : (finiteSupport F ∪ finiteSupport y ∪ ⋃ i, finiteSupport (x i)).Finite :=
    ((finiteSupport_finite hF).union (finiteSupport_finite hy)).union
      (Set.finite_iUnion fun i => finiteSupport_finite (hx i))
  let places := hs.toFinset
  have hFs : finiteSupport F ⊆ ↑places :=
    fun _ hv => hs.mem_toFinset.mpr (Or.inl (Or.inl hv))
  have hys : finiteSupport y ⊆ ↑places :=
    fun _ hv => hs.mem_toFinset.mpr (Or.inl (Or.inr hv))
  have hxs (i : I) : finiteSupport (x i) ⊆ ↑places :=
    fun _ hv => hs.mem_toFinset.mpr (Or.inr (Set.mem_iUnion.mpr ⟨i, hv⟩))
  have ha := weighted_local_bound (Finset.univ : Finset (InfinitePlace K))
    Finset.univ (fun v => (v.mult : ℝ)) c
    (fun i v => Real.log (⨆ j, v (x i j))) (fun v => Real.log (⨆ j, v (y j)))
    (fun v => Real.log (⨆ j, v (F j))) m error
    (fun _ _ => Nat.cast_nonneg _) (fun v _ => hinf v)
  have hb := weighted_local_bound places Finset.univ (fun _ => (1 : ℝ)) c
    (fun i v => Real.log (⨆ j, v (x i j))) (fun v => Real.log (⨆ j, v (y j)))
    (fun v => Real.log (⨆ j, v (F j))) m 0
    (fun _ _ => zero_le_one) (fun v _ => by simpa only [add_zero] using hfin v)
  simp only [one_mul, mul_zero, add_zero] at hb
  rw [logHeight_eq_sums hF hFs, logHeight_eq_sums hy hys,
    NumberField.totalWeight_eq_sum_mult, Nat.cast_sum]
  simp_rw [fun i => logHeight_eq_sums (hx i) (hxs i)]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith only [ha, hb]


/-- Absolute normalization of the projective logarithmic height over K. -/
noncomputable def normalizedHeight (x : J → K) : ℝ :=
  Height.logHeight x / (Height.totalWeight K : ℝ)

/-- Inequality (1) of §2 for any finite family of positive blocks. The local
estimates and the height identity may come from any vector in the family
with the common coefficient bound A. -/
theorem height_comparison
    (x : ∀ i, D i → K) (y F : J → K) (c : I → ℕ) {m e : ℕ} (hm : 0 < m)
    (A : ℝ) (hx : ∀ i, x i ≠ 0) (hy : y ≠ 0) (hF : F ≠ 0)
    (hpower : Height.logHeight F = ((m * (e + 1) : ℕ) : ℝ) * Height.logHeight y)
    (hinf : ∀ v : InfinitePlace K,
      Real.log (⨆ j, v (F j)) ≤
        m * (∑ i, (c i : ℝ) * Real.log (⨆ j, v (x i j))) +
        m * Real.log (⨆ j, v (y j)) + Real.log A)
    (hfin : ∀ v : FinitePlace K,
      Real.log (⨆ j, v (F j)) ≤
        m * (∑ i, (c i : ℝ) * Real.log (⨆ j, v (x i j))) +
        m * Real.log (⨆ j, v (y j))) :
    (e : ℝ) * normalizedHeight y ≤
      (∑ i, (c i : ℝ) * normalizedHeight (x i)) + Real.log A / m := by
  have h := cancel_power hm hpower
    (logHeight_bound x y F (fun i => (c i : ℝ)) m (Real.log A) hx hy hF hinf hfin)
  have hw : (0 : ℝ) < Height.totalWeight K := by exact_mod_cast NumberField.totalWeight_pos K
  unfold normalizedHeight
  simp only [← mul_div_assoc, ← Finset.sum_div]
  apply (div_le_iff₀ hw).mpr
  rw [add_mul, div_mul_cancel₀ _ hw.ne']
  exact h.trans_eq (by ring)

theorem error_nonneg {A : ℝ} (hA : 1 ≤ A) (m : ℕ) : 0 ≤ Real.log A / m :=
  div_nonneg (Real.log_nonneg hA) (Nat.cast_nonneg _)

end Q476.GeomPlaces
