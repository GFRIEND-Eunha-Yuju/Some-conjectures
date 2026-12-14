import Q472.Univariate.Regroup

/-! Recover every coefficient of a polynomial grouped along a progression.
The evaluator takes a finite list of bases and reads the original weights
only in degrees from zero through the common bound. -/

namespace Q472.Univariate.EffectiveCoeff

variable {ι K : Type*} [Field K]

def coeff [DecidableEq K] (us : List ι) (a : ι → Kˣ) (c : ι → ℕ → K)
    (d b period : ℕ) (u : Kˣ) (k : ℕ) : K :=
  (us.map fun i =>
    if a i ^ period = u then
      (∑ j ∈ Finset.range (d + 1), c i j *
        ((period : K) ^ k * (b : K) ^ (j - k) * (j.choose k : K))) * (a i : K) ^ b
    else 0).sum

private theorem affine_pow (b t : K) (j k : ℕ) :
    ((Polynomial.C b + Polynomial.C t * Polynomial.X) ^ j).coeff k =
      t ^ k * b ^ (j - k) * (j.choose k : K) := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  simp only [mul_pow, ← Polynomial.C_eq_natCast, ← Polynomial.C_pow,
    Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]
  rw [Finset.sum_eq_single k]
  · simp only [Polynomial.coeff_X_pow_self, mul_one]
  · intro l _ hne
    simp [Polynomial.coeff_X_pow, Ne.symm hne]
  · intro hk
    have hlt : j < k := by
      simp only [Finset.mem_range] at hk
      omega
    simp only [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

theorem affine_coeff (p : Polynomial K) (c : ℕ → K) (d b period k : ℕ)
    (hd : p.natDegree ≤ d) (hc : ∀ j ≤ d, c j = p.coeff j) :
    (p.comp (Polynomial.C (b : K) + Polynomial.C (period : K) * Polynomial.X)).coeff k =
      ∑ j ∈ Finset.range (d + 1), c j *
        ((period : K) ^ k * (b : K) ^ (j - k) * (j.choose k : K)) := by
  rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd), Polynomial.sum_comp,
    Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Polynomial.C_mul_comp, Polynomial.X_pow_comp, Polynomial.coeff_C_mul,
    affine_pow, hc j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

private theorem list_sum_eq (us : List ι) (s : Finset ι) (hu : us.Nodup)
    (hs : ∀ i, i ∈ us ↔ i ∈ s) (f : ι → K) :
    (us.map f).sum = ∑ i ∈ s, f i := by
  have he : (⟨(us : Multiset ι), Multiset.coe_nodup.mpr hu⟩ : Finset ι) = s := by
    ext i
    exact (Multiset.mem_coe).trans (hs i)
  rw [← he, Finset.sum_mk, Multiset.map_coe, Multiset.sum_coe]

theorem coeff_eq [DecidableEq K] (us : List ι) (a : ι → Kˣ) (c : ι → ℕ → K)
    (d b period : ℕ) (u : Kˣ) (k : ℕ) (s : Finset ι) (p : ι → Polynomial K)
    (hu : us.Nodup) (hs : ∀ i, i ∈ us ↔ i ∈ s)
    (hd : ∀ i ∈ s, (p i).natDegree ≤ d)
    (hc : ∀ i ∈ s, ∀ j ≤ d, c i j = (p i).coeff j) :
    coeff us a c d b period u k = (Regroup.coeff s a p b period u).coeff k := by
  rw [coeff, list_sum_eq us s hu hs, Regroup.coeff, Polynomial.finsetSum_coeff,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : a i ^ period = u
  · simp only [if_pos h, Polynomial.coeff_mul_C,
      affine_coeff (p i) (c i) d b period k (hd i hi) (hc i hi)]
  · simp only [if_neg h]

end Q472.Univariate.EffectiveCoeff
