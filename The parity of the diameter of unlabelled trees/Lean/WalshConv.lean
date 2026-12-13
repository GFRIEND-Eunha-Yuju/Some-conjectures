import Mathlib
open Filter Topology
namespace Walsh

private theorem profile_zero (w y : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hw1 : 0 < w 1) (hw2 : 0 < w 2) (hs : HasSum w 1)
    (B : ℝ) (hb : ∀ i, |y i| ≤ B)
    (hy : ∀ i, y i + ∑' k, w k * y (i+k) = 0) : y 0 = 0 := by
  let M := ⨆ i, |y i|
  have hm (i : ℕ) : |y i| ≤ M := le_ciSup (show BddAbove (Set.range (fun i => |y i|)) from
    ⟨B, by rintro _ ⟨j,rfl⟩; exact hb j⟩) i
  have defect (s : ℝ) (hsign : |s| = 1) (i k : ℕ) :
      w k * (M + s * y (i+k)) ≤ M - s * y i := by
    have sm : Summable (fun j => w j * y (i+j)) :=
      (hs.summable.mul_right B).of_norm_bounded (fun j => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw j)]
        exact mul_le_mul_of_nonneg_left (hb _) (hw _))
    have hh : HasSum (fun j => w j * (M + s * y (i+j))) (M - s * y i) := by
      have h := (hs.mul_right M).add (sm.hasSum.mul_left s)
      rw [show (∑' j, w j * y (i+j)) = - y i by linarith [hy i], one_mul,
        mul_neg, ← sub_eq_add_neg] at h
      convert h using 1
      funext j
      ring
    rw [← hh.tsum_eq]
    apply hh.summable.le_tsum k
    intro j _
    apply mul_nonneg (hw j)
    have hh' := neg_abs_le (s * y (i+j))
    rw [abs_mul, hsign, one_mul] at hh'
    linarith [hm (i+j)]
  let D := w 2 + w 1 ^ 2
  have hd : 0 < D := by unfold D; positivity
  have mh : M ≤ M - (2 * w 2 * w 1 ^ 2 * M) / D := by
    apply ciSup_le
    intro i
    obtain ⟨s, hsign, he⟩ : ∃ s : ℝ, |s| = 1 ∧ s * y i = |y i| := by
      rcases le_total 0 (y i) with h | h
      · exact ⟨1,abs_one,by rw [one_mul, abs_of_nonneg h]⟩
      · exact ⟨-1,by simp,by rw [neg_one_mul, abs_of_nonpos h]⟩
    rw [← he, le_sub_comm, div_le_iff₀ hd]
    have h1 := mul_le_mul_of_nonneg_left (defect s hsign i 1) (le_of_lt hw2)
    have h2 := mul_le_mul_of_nonneg_left (defect s hsign i 2) (sq_nonneg (w 1))
    have h3 := mul_le_mul_of_nonneg_left (defect (-s) (by rwa [abs_neg]) (i+1) 1)
      (mul_nonneg hw1.le hw2.le)
    unfold D
    linarith only [h1,h2,h3]
  have hM : M ≤ 0 := by
    by_contra! h
    have : 0 < (2 * w 2 * w 1 ^ 2 * M) / D := by positivity
    linarith
  exact abs_nonpos_iff.mp ((hm 0).trans hM)

theorem conv_limit (w p : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (_hw0 : w 0 = 0)
    (hw1 : 0 < w 1) (hw2 : 0 < w 2) (hs : HasSum w 1)
    (hp : ∃ B, ∀ n, |p n| ≤ B) (a : ℝ)
    (h : Tendsto (fun n => p n + ∑' k, w k * p (n-k)) atTop (𝓝 a)) :
    Tendsto p atTop (𝓝 (a/2)) := by
  obtain ⟨B, hb⟩ := hp
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hbad
  rw [eventually_atTop] at hbad
  push Not at hbad
  choose φ hφ hbad' using hbad
  have htφ : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  let q := fun n i : ℕ => p (φ n - i)
  have hcomp : IsCompact {x : ℕ → ℝ | ∀ i, x i ∈ Set.Icc (-B) B} :=
    by simpa only [Set.pi, Set.mem_univ, forall_const] using (isCompact_univ_pi (fun _ : ℕ => (isCompact_Icc : IsCompact (Set.Icc (-B) B))))
  obtain ⟨x,hx,ψ,hψ,hl⟩ := hcomp.tendsto_subseq (x := q) (fun n i => abs_le.mp (hb _))
  have hx' (i : ℕ) : |x i| ≤ B := abs_le.mpr (hx i)
  have lim (i : ℕ) : Tendsto (fun n => p (φ (ψ n) - i)) atTop (𝓝 (x i)) :=
    tendsto_pi_nhds.mp hl i
  have eq (i : ℕ) : x i + ∑' k, w k * x (i+k) = a := by
    have lt : Tendsto (fun n => ∑' k, w k * p (φ (ψ n) - (i+k))) atTop
        (𝓝 (∑' k, w k * x (i+k))) := by
      apply tendsto_tsum_of_dominated_convergence (hs.summable.mul_right B)
      · exact fun k => (lim (i+k)).const_mul _
      · exact Eventually.of_forall fun n k => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw k)]
          exact mul_le_mul_of_nonneg_left (hb _) (hw _)
    apply tendsto_nhds_unique ((lim i).add lt)
    simpa only [Function.comp_def, Nat.sub_sub] using
      h.comp ((tendsto_sub_atTop_nat i).comp (htφ.comp hψ.tendsto_atTop))
  have hz : x 0 - a/2 = 0 := by
    apply profile_zero w (fun i => x i - a/2) hw hw1 hw2 hs (B+|a/2|)
    · exact fun i => (abs_sub _ _).trans (add_le_add_left (hx' i) _)
    intro i
    have sm : Summable (fun j => w j * x (i+j)) :=
      (hs.summable.mul_right B).of_norm_bounded (fun j => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw j)]
        exact mul_le_mul_of_nonneg_left (hx' _) (hw _))
    simp only [mul_sub]
    rw [sm.tsum_sub (hs.summable.mul_right (a/2)), (hs.mul_right (a/2)).tsum_eq]
    linarith [eq i]
  have hzero : Tendsto (fun n => p (φ (ψ n))) atTop (𝓝 (a/2)) := by
    simpa only [Nat.sub_zero, sub_eq_zero.mp hz, Function.comp_def] using lim 0
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hzero ε hε).exists
  exact (not_lt_of_ge (hbad' (ψ n))) hn
end Walsh
