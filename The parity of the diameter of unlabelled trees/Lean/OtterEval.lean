import Mathlib

open PowerSeries Finset
namespace Walsh.Otter

private theorem evpow (F : PowerSeries ℝ) (hf : ∀ n, 0 ≤ coeff n F)
    (k n : ℕ) : 0 ≤ coeff n (F^k) := by
  induction k generalizing n with
  | zero => rw [pow_zero, coeff_one]; split <;> simp
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    exact sum_nonneg fun p _ => mul_nonneg (ih p.1) (hf p.2)

private theorem evagree (F G : PowerSeries ℝ) (m : ℕ)
    (h : ∀ i < m, coeff i F = coeff i G)
    (k n : ℕ) (hn : n < m) : coeff n (F^k) = coeff n (G^k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have he : p.1 + p.2 = n := mem_antidiagonal.mp hp
    rw [ih _ (by omega), h _ (by omega)]

private theorem evrow (F : PowerSeries ℝ) (h0 : coeff 0 F = 0) (n : ℕ) :
    HasSum (fun k => coeff n (F^k) / (k.factorial : ℝ)) (coeff n (subst F (exp ℝ))) := by
  have h := HasSubst.of_constantCoeff_zero' (a := F) (by rw [← coeff_zero_eq_constantCoeff]; exact h0)
  rw [coeff_subst' h]
  have hs := coeff_subst_finite' h (exp ℝ) n
  classical
  rw [finsum_def, dite_eq_left hs]
  refine (hasSum_sum_of_ne_finset_zero (s := hs.toFinset) (f := fun k => coeff k (exp ℝ) • coeff n (F^k)) (fun k hk => by simpa [Function.mem_support, Nat.factorial_ne_zero] using hk)).congr_fun ?_
  intro k
  simp [coeff_exp, div_eq_mul_inv, mul_comm]

theorem eval_nonneg (F : PowerSeries ℝ) (hf : ∀ n, 0 ≤ coeff n F)
    (h0 : coeff 0 F = 0) (n : ℕ) : 0 ≤ coeff n (subst F (exp ℝ)) :=
  (evrow F h0 n).nonneg fun k => div_nonneg (evpow F hf k n) (by positivity)

set_option maxHeartbeats 1200000 in
theorem eval_sum (F : PowerSeries ℝ) (hf : ∀ n, 0 ≤ coeff n F) (h0 : coeff 0 F = 0)
    {x a : ℝ} (hx : 0 ≤ x) (ha : HasSum (fun n => coeff n F*x^n) a) :
    HasSum (fun n => coeff n (subst F (exp ℝ))*x^n) (Real.exp a) := by
  have hp (k : ℕ) : HasSum (fun n => coeff n (F^k)*x^n) (a^k) := by
    induction k with
    | zero =>
      rw [pow_zero a]
      refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n => ?_
      by_cases hn : n = 0 <;> simp [coeff_one,hn]
    | succ k ih =>
      have ht := hasSum_sum_range_mul_of_summable_norm ih.summable.norm ha.summable.norm
      rw [ih.tsum_eq, ha.tsum_eq] at ht
      rw [pow_succ a]
      refine ht.congr_fun fun n => ?_
      rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (F^k) * coeff j F), Finset.sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have ex : x^n = x^i * x^(n-i) := by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
      rw [ex]
      ring
  let t : ℕ × ℕ → ℝ := fun p => coeff p.2 (F^p.1) / (p.1.factorial:ℝ) * x^p.2
  have hr (k : ℕ) : HasSum (fun n => t (k,n)) (a^k / k.factorial) := by
    simpa only [t, div_mul_eq_mul_div] using (hp k).div_const (k.factorial:ℝ)
  have he : HasSum (fun k : ℕ => a^k / k.factorial) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp a
  have ht : Summable t := by
    refine (summable_prod_of_nonneg (f := t) (fun p =>
      mul_nonneg (div_nonneg (evpow F hf _ _) (by positivity)) (pow_nonneg hx _))).2
      ⟨fun k => (hr k).summable, ?_⟩
    simp_rw [fun k => (hr k).tsum_eq]
    exact he.summable
  have ht' : HasSum t (Real.exp a) := by
    rw [← (ht.hasSum.prod_fiberwise hr).unique he]
    exact ht.hasSum
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr ht').prod_fiberwise fun n => (evrow F h0 n).mul_right (x^n)

theorem eval_le (F : PowerSeries ℝ) (hf : ∀ n, 0 ≤ coeff n F) (h0 : coeff 0 F = 0)
    {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (∑ n ∈ range m, coeff n (subst F (exp ℝ))*x^n) ≤ Real.exp (∑ n ∈ range m, coeff n F*x^n) := by
  let G : PowerSeries ℝ := PowerSeries.mk fun n => if n < m then coeff n F else 0
  have hg (n : ℕ) : 0 ≤ coeff n G := by
    simp only [G, coeff_mk]
    split <;> simp [hf]
  have hg0 : coeff 0 G = 0 := by simp [G, h0]
  have he (n : ℕ) (hn : n < m) : coeff n F = coeff n G := by simp [G,hn]
  have hs : HasSum (fun n => coeff n G*x^n) (∑ n ∈ range m, coeff n F*x^n) := by
    have hsum := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (f := fun n => coeff n G*x^n) (s := range m)
      (fun n hn => by simp [G, show ¬ n < m from mt mem_range.mpr hn])
    convert hsum using 1
    exact sum_congr rfl fun n hn => by rw [he n (mem_range.mp hn)]
  refine le_trans (le_of_eq ?_) (sum_le_hasSum (range m)
    (fun n _ => mul_nonneg (eval_nonneg G hg hg0 n) (pow_nonneg hx n)) (eval_sum G hg hg0 hx hs))
  refine sum_congr rfl fun n hn => ?_
  have eq : coeff n (subst F (exp ℝ)) = coeff n (subst G (exp ℝ)) := by
    apply (evrow F h0 n).unique
    simpa only [fun k => evagree F G m he k n (mem_range.mp hn)] using evrow G hg0 n
  rw [eq]

end Walsh.Otter

