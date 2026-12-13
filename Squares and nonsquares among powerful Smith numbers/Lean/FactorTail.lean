import Factor

namespace Smith
open Finset Filter

private theorem log_sum_prod (l : List ℕ) (hl : ∀ p ∈ l, p ≠ 0) :
    10^(l.map (Nat.log 10)).sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 10 (hl p (by simp)))
      (ih (fun q h => hl q (by simp [h])))

private theorem F_major (e : ℕ → ℝ)
    (he : ∀ p, (S p : ℝ) ≤ (4.5 + 1/20000 : ℝ) * (Nat.log 10 p : ℝ) + e p)
    (l : List ℕ) :
    ((l.map S).sum : ℝ) ≤ (4.5 + 1/20000 : ℝ) * ((l.map (Nat.log 10)).sum : ℝ) +
      (l.map e).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith [he p]

private theorem map_nonneg (e : ℕ → ℝ) (he : ∀ p, 0 ≤ e p) (l : List ℕ) :
    0 ≤ (l.map e).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonneg (he p) ih

private theorem F_tail_count (e : ℕ → ℝ)
    (he : ∀ p, (S p : ℝ) ≤ (4.5 + 1/20000 : ℝ) * (Nat.log 10 p : ℝ) + e p)
    (hne : ∀ p, 0 ≤ e p) (k : ℕ) :
    (((range (10^(10000*k))).filter (fun m => 45000*k+k < F m)).card : ℝ) * (k:ℝ) / 2 ≤
      ∑ n ∈ range (10^(10000*k)), (n.primeFactorsList.map e).sum := by
  let T := (range (10^(10000*k))).filter (fun m => 45000*k+k < F m)
  calc
    _ = ∑ _m ∈ T, (k:ℝ)/2 := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
    _ ≤ ∑ m ∈ T, (m.primeFactorsList.map e).sum := by
      apply sum_le_sum
      intro m hm
      obtain ⟨h, hF⟩ := mem_filter.mp hm
      have hmpos : m ≠ 0 := by
        intro hz
        simp [hz, F] at hF
      have hlog : (m.primeFactorsList.map (Nat.log 10)).sum ≤ 10000*k := by
        have b := log_sum_prod m.primeFactorsList
          (fun _ hx => (Nat.pos_of_mem_primeFactorsList hx).ne')
        rw [Nat.prod_primeFactorsList hmpos] at b
        exact (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 10)).mp
          (b.trans (mem_range.mp h).le)
      have hf : (45000:ℝ)*k+k < ((m.primeFactorsList.map S).sum : ℝ) := by
        unfold F at hF
        exact_mod_cast hF
      have hl : ((m.primeFactorsList.map (Nat.log 10)).sum : ℝ) ≤ (10000:ℝ)*k := by
        exact_mod_cast hlog
      linarith [F_major e he m.primeFactorsList]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun m _ _ => map_nonneg e hne m.primeFactorsList)

private theorem decades (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range k, ∑ n ∈ Ico (10^i) (10^(i+1)), f n) = ∑ n ∈ Ico 1 (10^k), f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    apply sum_Ico_consecutive
    · exact Nat.one_le_pow _ _ (by decide)
    · exact Nat.pow_le_pow_right (by decide) (by omega)

theorem F_sparse_aux (e : ℕ → ℝ)
    (he : ∀ p, (S p : ℝ) ≤ (4.5 + 1/20000 : ℝ) * (Nat.log 10 p : ℝ) + e p)
    (hne : ∀ p, 0 ≤ e p)
    (agg : ∀ N : ℕ, (∑ n ∈ Finset.range N, (n.primeFactorsList.map e).sum) ≤
      2 * (N:ℝ) * (∑ p ∈ Finset.Icc 2 N, e p / (p:ℝ)))
    (avg : Tendsto (fun k : ℕ => (∑ n ∈ Finset.Ico (10^k) (10^(k+1)),
      e n / (n : ℝ))) atTop (nhds 0)) :
    Tendsto (fun k : ℕ => (((Finset.range (10^(10000*k))).filter
      (fun m => 45000*k+k < F m)).card : ℝ) / (10:ℝ)^(10000*k)) atTop (nhds 0) := by
  have t : Tendsto (fun k : ℕ => 10000*k+1) atTop atTop := by
    exact tendsto_atTop_mono (f := fun k : ℕ => k) (fun k => by omega) tendsto_id
  have lim := (avg.cesaro.comp t).const_mul (40004:ℝ)
  rw [mul_zero] at lim
  refine squeeze_zero' (Eventually.of_forall (fun k => by positivity)) ?_ lim
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Function.comp_apply]
  rw [decades (fun n => e n / (n : ℝ))]
  let N : ℕ := 10^(10000*k)
  let T := (range N).filter (fun m => 45000*k+k < F m)
  let A : ℝ := ∑ n ∈ Ico 1 (10^(10000*k+1)), e n / (n : ℝ)
  have b : (∑ p ∈ Icc 2 N, e p / (p:ℝ)) ≤ A := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp2, hpN⟩ := mem_Icc.mp hp
      exact mem_Ico.mpr ⟨by omega, lt_of_le_of_lt hpN
        (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 10) (Nat.lt_succ_self _))⟩
    · exact fun p _ _ => div_nonneg (hne p) (Nat.cast_nonneg _)
  have h : (T.card : ℝ) * (k:ℝ) / 2 ≤ 2 * (N:ℝ) * A :=
    (F_tail_count e he hne k).trans ((agg N).trans
      (mul_le_mul_of_nonneg_left b (by positivity)))
  have hN : 0 < (N:ℝ) := by unfold N; positivity
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hK : (0:ℝ) < 10000*k+1 := by positivity
  rw [show (10 : ℝ)^(10000*k) = (N : ℝ) by unfold N; norm_cast]
  change (T.card : ℝ) / (N:ℝ) ≤ 40004 * (((10000*k+1 : ℕ) : ℝ)⁻¹ * A)
  push_cast
  rw [inv_mul_eq_div, ← mul_div_assoc, div_le_div_iff₀ hN hK]
  linarith [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α := ℝ) T.card)]

end Smith

