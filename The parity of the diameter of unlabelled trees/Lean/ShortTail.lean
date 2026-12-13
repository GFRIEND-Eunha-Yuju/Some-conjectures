import ShortDefs
open Finset
noncomputable section
namespace Walsh

private lemma proper_part (n : ℕ) (hn : 0 < n) (a : ℕ → ℝ)
    (ha : ∀ d, 0 ≤ a d) {ρ q x : ℝ} (hρ : 0 < ρ) (hu : ρ < 1)
    (hb : ∀ d, a d * ρ ^ d ≤ 1) (hq : 0 < q) (hx : 0 ≤ x)
    (hxx : x ≤ q * Real.sqrt ρ) :
    (∑ d ∈ n.divisors, (d:ℝ) * a d) * x^n ≤
      (n:ℝ)^2 * q^n + (n:ℝ)*a n*x^n := by
  have hm : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩
  rw [← Finset.sum_erase_add _ _ hm, add_mul]
  refine add_le_add ?_ le_rfl
  rw [Finset.sum_mul]
  have hs : n.divisors.erase n ⊆ range n := by
    intro d hd
    obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp hd
    exact mem_range.mpr (lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.mem_divisors.mp hm').1) hne)
  calc
    _ ≤ ∑ d ∈ n.divisors.erase n, (n:ℝ)*q^n := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hne, hdv⟩ := mem_erase.mp hd
      have hdn := (Nat.mem_divisors.mp hdv).1
      have hlt : d < n := mem_range.mp (hs hd)
      have h2 : 2*d ≤ n := by
        have hp : 0 < n-d := by omega
        have := Nat.le_of_dvd hp (Nat.dvd_sub hdn (dvd_refl d))
        omega
      have hroot : Real.sqrt ρ ≤ 1 := by nlinarith [Real.sq_sqrt hρ.le]
      have hh : (Real.sqrt ρ)^n ≤ ρ^d := by
        simpa only [pow_mul, Real.sq_sqrt hρ.le] using
          pow_le_pow_of_le_one (Real.sqrt_nonneg ρ) hroot h2
      have hb' : a d * x^n ≤ q^n := by
        calc
          _ ≤ a d * (q * Real.sqrt ρ)^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxx n) (ha d)
          _ = a d * (Real.sqrt ρ)^n * q^n := by rw [mul_pow]; ring
          _ ≤ 1 * q^n := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hh (ha d)).trans (hb d)) (by positivity)
          _ = _ := one_mul _
      rw [mul_assoc]
      exact mul_le_mul (by exact_mod_cast hlt.le) hb' (mul_nonneg (ha d) (pow_nonneg hx _)) (by positivity)
    _ ≤ ∑ _d ∈ range n, (n:ℝ)*q^n := Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = _ := by simp; ring

theorem short_tail (r : ℕ → ℝ) (rLe : ℕ → ℕ → ℝ)
    (h0 : ∀ d h, 0 ≤ rLe d h) (hle : ∀ d h, rLe d h ≤ r d)
    {ρ : ℝ} (hρ : 0 < ρ) (hu : ρ < 1)
    (hs : HasSum (fun n => r n * ρ ^ n) 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (N h : ℕ) (x : ℝ),
      0 ≤ x → x ≤ ρ*(1+ε) →
      (∑ k ∈ Finset.range (N-1), (∑ d ∈ (k+1).divisors, (d:ℝ) * rLe d h)*x^(k+1)) ≤ C + D N (fun n => rLe n h) x := by
  obtain ⟨q, hq, hqu⟩ := exists_between (show Real.sqrt ρ < 1 by nlinarith [Real.sq_sqrt hρ.le])
  have hq0 := (Real.sqrt_pos.mpr hρ).trans hq
  let f : ℕ → ℝ := fun n => (n:ℝ)^2 * q^n
  have hf : Summable f := summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hqu)
  have hε : 0 < q * Real.sqrt ρ / ρ - 1 := by
    rw [sub_pos, lt_div_iff₀ hρ]
    nlinarith [Real.sq_sqrt hρ.le, Real.sqrt_pos.mpr hρ]
  refine ⟨max 1 (∑' i, f i), le_max_left _ _, _, hε, ?_⟩
  intro N h x hx hu'
  have hxx : x ≤ q * Real.sqrt ρ := hu'.trans_eq (by field_simp; ring)
  have hb (d : ℕ) : rLe d h * ρ ^ d ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (hle d h) (pow_nonneg hρ.le d)).trans ?_
    rw [← hs.tsum_eq]
    exact hs.summable.le_tsum d (by intro i hi; exact mul_nonneg ((h0 i 0).trans (hle i 0)) (pow_nonneg hρ.le _))
  have shift (g : ℕ → ℝ) (hg : g 0 = 0) :
      ∑ k ∈ range (N-1), g (k+1) = ∑ k ∈ range N, g k := by
    cases N with
    | zero => simp
    | succ m => simp [Finset.sum_range_succ', hg]
  calc
    _ ≤ ∑ k ∈ range (N-1), (f (k+1) + ((k+1:ℕ):ℝ)*rLe (k+1) h*x^(k+1)) :=
      Finset.sum_le_sum (fun k _ => proper_part (k+1) (by omega) _ (fun d => h0 d h) hρ hu hb hq0 hx hxx)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, shift f (by simp [f]), shift (fun i => (i:ℝ)*rLe i h*x^i) (by simp)]
      exact add_le_add ((hf.sum_le_tsum _ (by intro i hi; unfold f; positivity)).trans (le_max_right _ _)) le_rfl
end Walsh

