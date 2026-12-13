import Mathlib

namespace Q404
open Finset
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private def rowErr (b : ι → ℝ) (f : ι → ι → ℝ) (i : ι) : ℝ :=
  b i - ∑ j, f i j
private def colErr (d : ι → ℝ) (f : ι → ι → ℝ) (j : ι) : ℝ :=
  (∑ i, f i j) - d j

private def energy (b d : ι → ℝ) (f : ι → ι → ℝ) : ℝ :=
  (∑ i, (rowErr b f i)^2) + (∑ j, (colErr d f j)^2)

private lemma one_change (g g' : ι → ℝ) (i : ι) (h : ∀ k, k ≠ i → g' k = g k) :
    (∑ k, g' k) - ∑ k, g k = g' i - g i := by
  rw [← sum_sub_distrib, sum_eq_single i]
  · intro k _ hk
    rw [h k hk, sub_self]
  · simp

private lemma perturb (b d : ι → ℝ) (u f : ι → ι → ℝ)
    (hf : f ∈ Set.Icc 0 u)
    (hopt : ∀ g ∈ Set.Icc 0 u, energy b d f ≤ energy b d g)
    (i j : ι) (t : ℝ) (h0 : 0 ≤ f i j + t) (hu : f i j + t ≤ u i j) :
    0 ≤ t * (t - (rowErr b f i - colErr d f j)) := by
  let g := fun (k l : ι) => f k l + if k = i ∧ l = j then t else 0
  have hg : g ∈ Set.Icc 0 u := by
    constructor
    · intro k l
      change 0 ≤ f k l + if k = i ∧ l = j then t else 0
      split
      · next h => obtain ⟨rfl,rfl⟩ := h; exact h0
      · rw [add_zero]; exact hf.1 k l
    · intro k l
      change f k l + (if k = i ∧ l = j then t else 0) ≤ u k l
      split
      · next h => obtain ⟨rfl,rfl⟩ := h; exact hu
      · rw [add_zero]; exact hf.2 k l
  have hr := one_change (fun k => (rowErr b f k)^2) (fun k => (rowErr b g k)^2) i
    (by intro k hk; simp [rowErr, g, hk])
  have hc := one_change (fun l => (colErr d f l)^2) (fun l => (colErr d g l)^2) j
    (by intro l hl; simp [colErr, g, hl])
  have hri : rowErr b g i = rowErr b f i - t := by
    simp [rowErr, g, sum_add_distrib] <;> ring
  have hcj : colErr d g j = colErr d f j + t := by
    simp [colErr, g, sum_add_distrib] <;> ring
  rw [hri] at hr
  rw [hcj] at hc
  have hh := hopt g hg
  unfold energy at hh
  linarith only [hr, hc, hh]

theorem fractional_flow (b d : ι → ℝ) (u : ι → ι → ℝ)
    (_hb : ∀ i, 0 ≤ b i) (_hd : ∀ j, 0 ≤ d j) (hu : ∀ i j, 0 ≤ u i j)
    (htotal : ∑ i, b i = ∑ j, d j)
    (hcut : ∀ X Y : Finset ι, (∑ i ∈ X, b i) - (∑ j ∈ Yᶜ, d j) ≤
      ∑ i ∈ X, ∑ j ∈ Y, u i j) :
    ∃ f : ι → ι → ℝ, (∀ i j, 0 ≤ f i j) ∧ (∀ i j, f i j ≤ u i j) ∧
      (∀ i, ∑ j, f i j = b i) ∧ (∀ j, ∑ i, f i j = d j) := by
  classical
  have hcont : Continuous (energy b d) := by
    unfold energy rowErr colErr
    fun_prop
  obtain ⟨f,hf,hopt⟩ := (isCompact_Icc (a := (0 : ι → ι → ℝ)) (b := u)).exists_isMinOn
    ⟨0, le_rfl, show (0 : ι → ι → ℝ) ≤ u from hu⟩ hcont.continuousOn
  have bound := perturb b d u f hf (fun g hg => hopt hg)
  let r := rowErr b f
  let s := colErr d f
  have sat (i j : ι) (h : s j < r i) : f i j = u i j := by
    refine le_antisymm (hf.2 i j) ?_
    by_contra! hl
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (sub_pos.mpr hl) (sub_pos.mpr h))
    obtain ⟨ha,hb⟩ := lt_min_iff.mp ht'
    have hz : 0 ≤ f i j := hf.1 i j
    exact (mul_neg_of_pos_of_neg ht (sub_neg.mpr hb)).not_ge
      (bound i j t (by linarith) (by linarith))
  have empty (i j : ι) (h : r i < s j) : f i j = 0 := by
    refine le_antisymm ?_ (hf.1 i j)
    by_contra! hl
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hl (sub_pos.mpr h))
    obtain ⟨ha,hb⟩ := lt_min_iff.mp ht'
    have hz : f i j ≤ u i j := hf.2 i j
    have hn : 0 < -t - (r i - s j) := by linarith
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hn).not_ge
      (bound i j (-t) (by linarith) (by linarith))
  let X := univ.filter (fun i => 0 < r i)
  let Y := univ.filter (fun j => s j ≤ 0)
  have hx (i) : i ∈ X ↔ 0 < r i := by simp [X]
  have hy (j) : j ∈ Y ↔ s j ≤ 0 := by simp [Y]
  have hy' (j) : j ∈ Yᶜ ↔ 0 < s j := by simp [hy]
  have huX : (∑ i ∈ X, ∑ j ∈ Y, u i j) = ∑ i ∈ X, ∑ j ∈ Y, f i j := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    exact (sat i j (lt_of_le_of_lt ((hy j).mp hj) ((hx i).mp hi))).symm
  have hcross : (∑ j ∈ Yᶜ, ∑ i, f i j) = ∑ i ∈ X, ∑ j ∈ Yᶜ, f i j := by
    rw [sum_comm (s := X)]
    refine sum_congr rfl fun j hj => (sum_subset (subset_univ X) ?_).symm
    intro i _ hi
    exact empty i j (lt_of_le_of_lt (le_of_not_gt (mt (hx i).mpr hi)) ((hy' j).mp hj))
  have hsplit : (∑ i ∈ X, ∑ j, f i j) =
      (∑ i ∈ X, ∑ j ∈ Y, f i j) + ∑ i ∈ X, ∑ j ∈ Yᶜ, f i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_add_sum_compl Y (f i)).symm
  have hsum : (∑ i ∈ X, r i) + (∑ j ∈ Yᶜ, s j) ≤ 0 := by
    unfold r rowErr s colErr
    rw [sum_sub_distrib, sum_sub_distrib, hcross, hsplit]
    have h := hcut X Y
    rw [huX] at h
    linarith
  have hr := fun i hi => ((hx i).mp hi).le
  have hs := fun j hj => ((hy' j).mp hj).le
  have hr0 : ∀ i, r i ≤ 0 := by
    intro i
    by_contra! h
    have ha := single_le_sum hr ((hx i).mpr h)
    linarith [sum_nonneg hs]
  have hs0 : ∀ j, s j ≤ 0 := by
    intro j
    by_contra! h
    have ha := single_le_sum hs ((hy' j).mpr h)
    linarith [sum_nonneg hr]
  have ht : (∑ i, r i) + (∑ j, s j) = 0 := by
    unfold r rowErr s colErr
    rw [sum_sub_distrib, sum_sub_distrib, htotal, sum_comm (f := f)]
    ring
  have hrz := sum_nonpos (s := univ) (f := r) (fun i _ => hr0 i)
  have hsz := sum_nonpos (s := univ) (f := s) (fun j _ => hs0 j)
  refine ⟨f, fun i j => hf.1 i j, fun i j => hf.2 i j, ?_, ?_⟩
  · intro i
    have he : ∑ k, r k = 0 := by linarith
    have hz := (sum_eq_zero_iff_of_nonpos (fun k _ => hr0 k)).mp he i (mem_univ _)
    exact (sub_eq_zero.mp hz).symm
  · intro j
    have he : ∑ k, s k = 0 := by linarith
    have hz := (sum_eq_zero_iff_of_nonpos (fun k _ => hs0 k)).mp he j (mem_univ _)
    exact sub_eq_zero.mp hz

end
end Q404

