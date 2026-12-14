import Q474.Arithmetic.Orders

/-! Arithmetic of a nonzero Laurent factorization on one progression. -/
namespace Q474.Arithmetic
open scoped BigOperators

variable {K ι : Type*} [Field K] [Fintype ι]

def pisotValue (c u : K) (w : ℕ) (f : ι → ℕ → K) (e : ι → ℕ) (m : ℕ) : K :=
  c * (u ^ w) ^ m * ∏ i, f i m ^ e i

def pisotRoot (b u : K) (d w : ℕ) (f : ι → ℕ → K) (e : ι → ℕ) (m : ℕ) : K :=
  b * (u ^ (w / d)) ^ m * ∏ i, f i m ^ (e i / d)

/-- The witness may vary with both the index and the factor. -/
def PisotIsolated (c u : K) (f : ι → ℕ → K) (m : ℕ) : Prop :=
  ∀ i, ∃ v : FiniteOrder K, v.ord c = 0 ∧ v.ord u = 0 ∧
    v.ord (f i m) = 1 ∧ ∀ j, j ≠ i → v.ord (f j m) = 0

variable {c u b : K} {d w m : ℕ} {f : ι → ℕ → K} {e : ι → ℕ}

theorem pisotValue_ne_zero (hc : c ≠ 0) (hu : u ≠ 0) (hf : ∀ i, f i m ≠ 0)
    (w : ℕ) (e : ι → ℕ) : pisotValue c u w f e m ≠ 0 :=
  mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ (pow_ne_zero _ hu)))
    (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hf i))

theorem pisotOrder_value (hc : c ≠ 0) (hu : u ≠ 0) (hf : ∀ i, f i m ≠ 0)
    (hiso : PisotIsolated c u f m) (w : ℕ) (e : ι → ℕ) (i : ι) :
    ∃ v : FiniteOrder K, v.ord (pisotValue c u w f e m) = (e i : ℤ) := by
  obtain ⟨v, hvc, hvu, hi, hrest⟩ := hiso i
  have hv : v.ord (c * (u ^ w) ^ m) = 0 := by
    rw [v.mul hc (pow_ne_zero _ (pow_ne_zero _ hu)), v.at_power (pow_ne_zero _ hu),
      v.at_power hu, hvc, hvu, mul_zero, mul_zero, add_zero]
  exact ⟨v, v.at_isolated (mul_ne_zero hc (pow_ne_zero _ (pow_ne_zero _ hu)))
    hv (fun j => f j m) e hf i hi hrest⟩

theorem pisot_dvd_exponents (hc : c ≠ 0) (hu : u ≠ 0) (hf : ∀ i, f i m ≠ 0)
    (hiso : PisotIsolated c u f m) (hb : b ^ d = pisotValue c u w f e m) :
    ∀ i, d ∣ e i := by
  intro i
  obtain ⟨v, hv⟩ := pisotOrder_value hc hu hf hiso w e i
  have hb0 : b ^ d ≠ 0 := hb.symm ▸ pisotValue_ne_zero hc hu hf w e
  by_cases hd : d = 0
  · subst d
    rw [← hb, pow_zero, v.at_one] at hv
    have he : e i = 0 := by omega
    rw [he]
  have hb' : b ≠ 0 := by
    intro h
    exact hb0 (by rw [h, zero_pow hd])
  rw [← hb, v.at_power hb'] at hv
  refine ⟨(v.ord b).natAbs, ?_⟩
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hv.symm

/-- This identity holds even at the initial zeros of the factors. -/
theorem pisotRoot_pow (hw : d ∣ w) (he : ∀ i, d ∣ e i)
    (hb : b ^ d = c) (u : K) (f : ι → ℕ → K) (m : ℕ) :
    pisotRoot b u d w f e m ^ d = pisotValue c u w f e m := by
  have hgeom : ((u ^ (w / d)) ^ m) ^ d = (u ^ w) ^ m := by
    rw [← pow_mul, Nat.mul_comm m d, pow_mul, ← pow_mul u (w / d) d,
      Nat.div_mul_cancel hw]
  unfold pisotRoot pisotValue
  rw [mul_pow, mul_pow, hb, hgeom, ← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, Nat.div_mul_cancel (he i)]

theorem pisot_tail_iff (hc : c ≠ 0) (hu : u ≠ 0) (hw : d ∣ w)
    (hf : ∀ i, f i m ≠ 0) (hiso : PisotIsolated c u f m) :
    (∃ y : K, y ^ d = pisotValue c u w f e m) ↔
      (∀ i, d ∣ e i) ∧ ∃ b : K, b ^ d = c := by
  constructor
  · rintro ⟨y, hy⟩
    have he := pisot_dvd_exponents hc hu hf hiso hy
    have hpow := pisotRoot_pow hw he (one_pow d : (1 : K) ^ d = 1) u f m
    have hn := pisotValue_ne_zero (one_ne_zero : (1 : K) ≠ 0) hu hf w e
    refine ⟨he, y / pisotRoot 1 u d w f e m, ?_⟩
    rw [div_pow, hy, hpow, div_eq_iff hn]
    simp only [pisotValue, one_mul, mul_assoc]
  · rintro ⟨he, b, hb⟩
    exact ⟨pisotRoot b u d w f e m, pisotRoot_pow hw he hb u f m⟩

/-- An isolated tail gives a root on the whole progression or a bound on every hit. -/
theorem pisot_dichotomy (hc : c ≠ 0) (hu : u ≠ 0) (hw : d ∣ w)
    (e : ι → ℕ) (M : ℕ) (hf : ∀ m ≥ M, ∀ i, f i m ≠ 0)
    (hiso : ∀ m ≥ M, PisotIsolated c u f m) :
    (∃ b : K, b ^ d = c ∧ ∀ m, pisotRoot b u d w f e m ^ d = pisotValue c u w f e m) ∨
      (∀ m, (∃ y : K, y ^ d = pisotValue c u w f e m) → m < M) := by
  by_cases h : (∀ i, d ∣ e i) ∧ ∃ b : K, b ^ d = c
  · obtain ⟨he, b, hb⟩ := h
    exact Or.inl ⟨b, hb, pisotRoot_pow hw he hb u f⟩
  · right
    intro m hit
    exact lt_of_not_ge fun hm => h ((pisot_tail_iff hc hu hw (hf m hm) (hiso m hm)).mp hit)

end Q474.Arithmetic
