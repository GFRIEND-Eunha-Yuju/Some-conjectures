import Mathlib

/-! Counting simultaneous occurrences using ordered tuples without repetition. -/
namespace Q404

open Finset

theorem cycle_pack {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (s : Finset α) (p : α → ℝ) (w : β → ℝ)
    (occurs : α → β → Prop) [∀ a b, Decidable (occurs a b)]
    (k : ℕ) (C : ℝ) (hp : ∀ a, 0 ≤ p a) (hw : ∀ b, 0 ≤ w b) (hC : 0 ≤ C)
    (hcount : ∀ a ∈ s, k ≤ (univ.filter (occurs a)).card)
    (hjoint : ∀ f : Fin k ↪ β,
      (∑ a ∈ s with ∀ i, occurs a (f i), p a) ≤ C * ∏ i, w (f i)) :
    (k.factorial : ℝ) * ∑ a ∈ s, p a ≤ C * (∑ b, w b)^k := by
  classical
  have hmany (a : α) (ha : a ∈ s) :
      k.factorial ≤ (univ.filter (fun f : Fin k ↪ β => ∀ i, occurs a (f i))).card := by
    let t := univ.filter (occurs a)
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin k) ≤ Fintype.card ↥t by simpa only [Fintype.card_fin, Fintype.card_coe] using hcount a ha)
    let u := univ.filter (fun f : Fin k ↪ β => ∀ i, occurs a (f i))
    let F : Equiv.Perm (Fin k) → ↥u := fun σ =>
      ⟨⟨fun i => (g (σ i)).val, fun _ _ h => σ.injective (g.injective (Subtype.ext h))⟩,
        mem_filter.mpr ⟨mem_univ _, fun i => (mem_filter.mp (g (σ i)).property).2⟩⟩
    have hi : Function.Injective F := by
      intro σ τ h
      apply Equiv.ext
      intro i
      exact g.injective (Subtype.ext (congrArg (fun z : ↥u => z.val i) h))
    simpa only [Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] using Fintype.card_le_of_injective F hi
  calc
    _ ≤ ∑ a ∈ s, ∑ f : Fin k ↪ β, if ∀ i, occurs a (f i) then p a else 0 := by
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmany a ha) (hp a)
    _ ≤ ∑ f : Fin k ↪ β, C * ∏ i, w (f i) := by
      rw [sum_comm]
      refine sum_le_sum fun f _ => ?_
      rw [← sum_filter]
      exact hjoint f
    _ ≤ ∑ f : Fin k → β, C * ∏ i, w (f i) := by
      let e : (Fin k ↪ β) ↪ (Fin k → β) :=
        ⟨fun f => f, fun _ _ h => Function.Embedding.ext (congrFun h)⟩
      have h := sum_le_sum_of_subset_of_nonneg
        (subset_univ (univ.map e)) (f := fun f : Fin k → β => C * ∏ i, w (f i))
        (fun _ _ _ => mul_nonneg hC (prod_nonneg fun _ _ => hw _))
      rw [sum_map] at h
      exact h
    _ = _ := by
      rw [← mul_sum, ← Fintype.prod_sum (fun _ : Fin k => w)]
      simp

end Q404
