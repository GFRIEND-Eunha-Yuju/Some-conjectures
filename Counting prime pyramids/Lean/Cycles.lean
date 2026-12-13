import CyclesBase
import CyclesPack
namespace Q404
open Finset
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J k : ℕ}

omit [Fintype ι] in
theorem walk_product (R : ι → ι → ℝ) (σ : Equiv.Perm ι)
    (w : ShortWalk ι J) (hw : Follows σ w) :
    ∏ i ∈ walkSupport w, R i (σ i) = walkWt R w.1.val w.2 := by
  unfold walkSupport
  rw [prod_image hw.1.injOn, Fin.prod_univ_castSucc]
  simp only [hw.2.1, hw.2.2, walkWt]

omit [Fintype ι] in
theorem follows_agree {σ τ : Equiv.Perm ι} {w : ShortWalk ι J}
    (hs : Follows σ w) (ht : Follows τ w) (i : ι) (hi : i ∈ walkSupport w) :
    σ i = τ i := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hi
  induction a using Fin.lastCases with
  | last => exact hs.2.2.trans ht.2.2.symm
  | cast j => exact (hs.2.1 j).trans (ht.2.1 j).symm

omit [Fintype ι] in
theorem walks_card (f : Fin k ↪ ShortWalk ι J) :
    (univ.biUnion (fun i => walkSupport (f i))).card ≤ k * J := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i : Fin k, J := by
      apply sum_le_sum
      intro i _
      exact card_image_le.trans (by simp)
    _ = _ := by simp

theorem shortPacked_bound (s : Finset (Equiv.Perm ι)) (p : Equiv.Perm ι → ℝ)
    (hp : ∀ σ, 0 ≤ p σ) {C b : ℝ} (hC : 0 ≤ C) (R : ι → ι → ℝ)
    (hR : ∀ i j, 0 ≤ R i j) (hs : ∀ i, ∑ j, R i j = 1) (hmax : ∀ i j, R i j ≤ b)
    (hfix : ∀ (t : Finset ι) (τ : Equiv.Perm ι), t.card ≤ k * J →
      (∑ σ ∈ s with ∀ i ∈ t, σ i = τ i, p σ) ≤ C * ∏ i ∈ t, R i (τ i)) :
    (k.factorial : ℝ) * (∑ σ ∈ s with ShortPacked σ J k, p σ) ≤
      C * ((J : ℝ) * (Fintype.card ι * b)) ^ k := by
  let W : ShortWalk ι J → ℝ := fun w => walkWt R w.1.val w.2
  have hW : ∀ w, 0 ≤ W w := by
    intro w
    exact mul_nonneg (prod_nonneg fun _ _ => hR _ _) (hR _ _)
  have hwSum : ∑ w, W w ≤ (J : ℝ) * (Fintype.card ι * b) := by
    rw [Fintype.sum_sigma]
    refine (sum_le_sum (fun (i : Fin J) _ => walkWt_sum_le R hR hs hmax i.val)).trans ?_
    simp
  let T : Equiv.Perm ι → Finset (ShortWalk ι J) :=
    fun σ => if h : ShortPacked σ J k then Classical.choose h else ∅
  have hT (σ : Equiv.Perm ι) (h : ShortPacked σ J k) :
      k ≤ (T σ).card ∧ (∀ w ∈ T σ, Follows σ w) ∧
        (T σ : Set (ShortWalk ι J)).PairwiseDisjoint walkSupport := by
    simp only [T, dite_eq_left h]
    exact Classical.choose_spec h
  let S := s.filter (fun σ => ShortPacked σ J k)
  have bound (f : Fin k ↪ ShortWalk ι J) :
      (∑ σ ∈ S with ∀ i, f i ∈ T σ, p σ) ≤ C * ∏ i, W (f i) := by
    by_cases hx : (S.filter (fun σ => ∀ i, f i ∈ T σ)).Nonempty
    · obtain ⟨τ,hτ⟩ := hx
      obtain ⟨ht,htf⟩ := mem_filter.mp hτ
      obtain ⟨_,hf,hd⟩ := hT τ (mem_filter.mp ht).2
      have dis : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun i => walkSupport (f i)) := by
        intro i _ j _ hij
        exact hd (htf i) (htf j) (f.injective.ne hij)
      refine le_trans ?_ ((hfix _ τ (walks_card f)).trans ?_)
      · apply sum_le_sum_of_subset_of_nonneg _ (fun σ _ _ => hp σ)
        intro σ hσ
        obtain ⟨ha,ha'⟩ := mem_filter.mp hσ
        refine mem_filter.mpr ⟨(mem_filter.mp ha).1, ?_⟩
        intro v hv
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
        exact follows_agree ((hT σ (mem_filter.mp ha).2).2.1 _ (ha' i)) (hf _ (htf i)) v hi
      · rw [prod_biUnion dis]
        exact le_of_eq (congrArg (C * ·) (prod_congr rfl fun i _ => walk_product R τ _ (hf _ (htf i))))
    · rw [not_nonempty_iff_eq_empty.mp hx, sum_empty]
      exact mul_nonneg hC (prod_nonneg fun i _ => hW _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun i _ => hW i) hwSum k) hC)
  refine cycle_pack S p W (fun σ w => w ∈ T σ) k C hp hW hC ?_ bound
  intro σ hσ
  simpa using (hT σ (mem_filter.mp hσ).2).1
end
end Q404

#print axioms Q404.shortPacked_bound
