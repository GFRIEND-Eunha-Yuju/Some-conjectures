import Mathlib

open Filter Topology PowerSeries Finset
namespace Walsh.Otter

private theorem tailMoment (p : ℕ → ℝ) (μ : ℝ) (hn : ∀ n, 0 ≤ p n)
    (hs : HasSum p 1) (hm : HasSum (fun n : ℕ => (n:ℝ)*p n) μ) :
    Tendsto (fun n => ∑ i ∈ range n, (1 - ∑ j ∈ range (i+1), p j)) atTop (𝓝 μ) := by
  have eq (n : ℕ) : (∑ i ∈ range n, (1 - ∑ j ∈ range (i+1), p j)) =
      (∑ j ∈ range n, (j:ℝ)*p j) + n * (1 - ∑ j ∈ range n, p j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ, sum_range_succ]
      push_cast
      ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hm.tendsto_sum_nat tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    rw [eq]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
      ((hs.summable.sum_le_tsum (range n) (fun i _ => hn i)).trans_eq hs.tsum_eq)))
  · intro n
    dsimp only
    rw [eq]
    have t1 := (hasSum_nat_add_iff' n).mpr hs
    have t2 := (hasSum_nat_add_iff' n).mpr hm
    have t3 := hasSum_le (f := fun k => (n:ℝ) * p (k+n))
      (g := fun k => ((k+n:ℕ):ℝ)*p (k+n))
      (fun k => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left n k) (hn _))
      (t1.mul_left (n : ℝ)) t2
    linarith

private theorem coeffVanish (P : PowerSeries ℝ) (h0 : coeff 0 P = 0)
    (n k : ℕ) (h : n < k) : coeff n (P^k) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_eq_zero fun i hi => ?_
    by_cases e : n - i = 0
    · simp [e,h0]
    · simp [ih i (by omega)]

private theorem renewEquation (P : PowerSeries ℝ) (h0 : coeff 0 P = 0)
    (n : ℕ) :
    (∑ k ∈ range (n+1), coeff n (P^k)) +
    (∑ i ∈ range n, (1 - ∑ j ∈ range (i+2), coeff j P) *
      (∑ k ∈ range (n-(i+1)+1), coeff (n-(i+1)) (P^k))) = 1 := by
  let Q : PowerSeries ℝ := PowerSeries.mk (fun i => 1 - ∑ j ∈ range (i+1), coeff j P)
  have hQ : Q * (1-X) = 1-P := by
    ext i
    rw [mul_sub, mul_one, map_sub, map_sub]
    cases i with
    | zero => simp [Q]
    | succ i =>
      rw [coeff_succ_mul_X, show coeff (i+1) (1:PowerSeries ℝ) = 0 by simp]
      simp only [Q, coeff_mk]
      rw [sum_range_succ _ (i+1)]
      ring
  let S := ∑ k ∈ range (n+1), P^k
  have hs : (Q*S)*(1-X) = 1-P^(n+1) := by
    rw [mul_right_comm,hQ, ← neg_sub P,neg_mul]
    unfold S
    rw [mul_geom_sum]
    ring
  have ho : ∀ i ≤ n, coeff i (Q*S) = 1 := by
    intro i hi
    have he := congrArg (coeff i) hs
    rw [mul_sub, mul_one, map_sub, map_sub, coeffVanish P h0 i (n+1) (by omega)] at he
    induction i with
    | zero => simpa using he
    | succ i ih =>
      rw [coeff_succ_mul_X, show coeff (i+1) (1:PowerSeries ℝ) = 0 by simp] at he
      have hm := congrArg (coeff i) hs
      rw [mul_sub, mul_one, map_sub, map_sub, coeffVanish P h0 i (n+1) (by omega)] at hm
      linarith [ih (by omega) hm]
  have hS (i : ℕ) (hi : i ≤ n) : coeff i S = ∑ k ∈ range (i+1), coeff i (P^k) := by
    unfold S
    rw [map_sum]
    exact (sum_subset (range_mono (by omega : i+1 ≤ n+1))
      (fun k _ hk => coeffVanish P h0 _ _ (by simp only [mem_range] at hk; omega))).symm
  have e := ho n le_rfl
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ',add_comm] at e
  simp only [Q,coeff_mk,zero_add,zero_add, Nat.sub_zero, sum_range_one,h0,sub_zero,one_mul] at e
  simp_rw [hS n le_rfl, hS _ (Nat.sub_le n _)] at e
  exact e

private theorem shrink (b q : ℕ → ℝ) (μ : ℝ) (hl : 1 ≤ μ) (hu : μ < 2)
    (hn : ∀ n, 0 ≤ q n)
    (hs : Tendsto (fun n => ∑ i ∈ range n, q i) atTop (𝓝 (μ-1)))
    (he : ∀ n, b n + ∑ i ∈ range n, q i * b (n-(i+1)) = 1) :
    Tendsto b atTop (𝓝 (1/μ)) := by
  have hμ : 0 < μ := by linarith
  have ht (n : ℕ) : (∑ i ∈ range n, q i) ≤ μ-1 :=
    ge_of_tendsto hs (eventually_atTop.2 ⟨n,fun m h => sum_le_sum_of_subset_of_nonneg
      (range_mono h) (fun i _ _ => hn i)⟩)
  have hb (n : ℕ) : 0 ≤ b n ∧ b n ≤ 1 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have h₁ : 0 ≤ ∑ i ∈ range n, q i * b (n-(i+1)) :=
        sum_nonneg fun i hi => mul_nonneg (hn i)
          (ih _ (by have := mem_range.mp hi; omega)).1
      have h₂ : (∑ i ∈ range n, q i * b (n-(i+1))) ≤ ∑ i ∈ range n, q i :=
        sum_le_sum fun i hi => mul_le_of_le_one_right (hn i)
          (ih _ (by have := mem_range.mp hi; omega)).2
      constructor <;> linarith [ht n,he n]
  let L := 1/μ
  have hL : 0 ≤ L := by unfold L; positivity
  have hL' : L ≤ 1 := (div_le_one hμ).2 hl
  have hLμ : L*μ=1 := div_mul_cancel₀ _ hμ.ne'
  have err (n : ℕ) : |b n-L| ≤ 1 := abs_le.mpr ⟨by linarith [(hb n).1],by linarith [(hb n).2]⟩
  have step (k : ℕ) : ∀ᶠ n in atTop, |b n-L| ≤ (μ/2)^k := by
    induction k with
    | zero => simpa using (Eventually.of_forall err : ∀ᶠ n in atTop, |b n-L| ≤ 1)
    | succ k ih =>
      obtain ⟨N,hN⟩ := eventually_atTop.mp ih
      let B := (μ/2)^k
      have hB : 0 < B := by unfold B; positivity
      have hsmall : μ-1-B*(2-μ)/4 < μ-1 := by nlinarith
      obtain ⟨K,hK⟩ := eventually_atTop.mp (hs.eventually (lt_mem_nhds hsmall))
      refine eventually_atTop.mpr ⟨N+K,fun n h => ?_⟩
      let S := fun m => ∑ i ∈ range m, q i
      have hKn := hK n (by omega)
      have hKK := hK K le_rfl
      have hsub : K ≤ n := by omega
      have hsum : |∑ i ∈ range n, q i * (b (n-(i+1))-L)| ≤ S K * B + (S n - S K) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [← sum_range_add_sum_Ico _ hsub]
        refine add_le_add ?_ ?_
        · unfold S
          rw [sum_mul]
          refine sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_of_nonneg (hn i)]
          exact mul_le_mul_of_nonneg_left (hN _ (by have := mem_range.mp hi; omega)) (hn i)
        · unfold S
          rw [← sum_Ico_eq_sub _ hsub]
          refine sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_of_nonneg (hn i)]
          exact mul_le_of_le_one_right (hn i) (err _)
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hsum
      rw [pow_succ]
      change |b n-L| ≤ B * (μ/2)
      have hsn : S n ≤ μ-1 := ht n
      have hsk : S K ≤ μ-1 := ht K
      change μ-1-B*(2-μ)/4 < S n at hKn
      change μ-1-B*(2-μ)/4 < S K at hKK
      rw [abs_le] at hsum ⊢
      unfold S at *
      constructor <;> nlinarith [he n, mul_nonneg (sub_nonneg.mpr hsn) hL,
        mul_nonneg (sub_nonneg.mpr hsn) (sub_nonneg.mpr hL')]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ μ/2)
    (by linarith)).eventually (gt_mem_nhds hε)).exists
  filter_upwards [step k] with n h
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h hk

theorem renew (P : PowerSeries ℝ) (μ : ℝ) (hn : ∀ n, 0 ≤ coeff n P)
    (h0 : coeff 0 P = 0) (hs : HasSum (fun n => coeff n P) 1)
    (hm : HasSum (fun n : ℕ => (n:ℝ)*coeff n P) μ) (hlt : μ < 2) :
    Tendsto (fun n => ∑ k ∈ range (n+1), coeff n (P^k)) atTop (𝓝 (1/μ)) := by
  let q := fun i => 1 - ∑ j ∈ range (i+2), coeff j P
  have hq (i : ℕ) : 0 ≤ q i := sub_nonneg.mpr ((hs.summable.sum_le_tsum (range (i+2)) (fun j _ => hn j)).trans_eq hs.tsum_eq)
  have hqs : Tendsto (fun n => ∑ i ∈ range n, q i) atTop (𝓝 (μ-1)) := by
    have h := ((tailMoment _ μ hn hs hm).comp (tendsto_add_atTop_nat 1)).sub_const 1
    apply h.congr'
    filter_upwards with n
    simp only [Function.comp_apply]
    rw [sum_range_succ']
    simp [q,h0]
  have hle : 1 ≤ μ := by
    have : 0 ≤ μ-1 := ge_of_tendsto hqs (Eventually.of_forall fun _ =>
      sum_nonneg fun i _ => hq i)
    linarith
  exact shrink _ q μ hle hlt hq hqs (renewEquation P h0)

#print axioms renew
end Walsh.Otter

