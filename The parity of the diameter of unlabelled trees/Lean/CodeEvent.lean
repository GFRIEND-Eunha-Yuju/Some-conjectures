import CodeTotal
import CodeInsertion
import WalshIneq

namespace Walsh.Code
open Finset
open scoped Classical

theorem event_level (n k h : ℕ) (hkn : k ≤ n) (s : Multiset (layer h).α)
    (hs : s ∈ root (layer h).low k) (P : Multiset (layer h).α → Prop)
    (hp : ∀ p ∈ bicentric h (n-k), P (p.toMultiset+s)) :
    bHeight (n-k) h ≤ (((centric h n).filter P).card:ℝ) := by
  let L := layer h
  let V := root L.low
  let U := root L.full
  have hu (j : ℕ) (t : Multiset L.α) : t ∈ U j ↔ (t.map L.w).sum + 1 = j := by
    simpa [U] using root_mem L.w L.full (fun _ => True) L.pos (by simpa using L.mem) j t
  have hv := root_mem L.w L.low L.P L.pos L.memLow
  have sub (i) : V i ⊆ U i := fun t ht => (hu i t).mpr ((hv i t).mp ht).1
  have avoid : ∀ i j x t, x ∈ exactHeight h i → t ∈ V j → x ∉ t := by
    intro i j x t hx ht hxt
    exact ((exact_mem h i x).mp hx).2 (((hv j t).mp ht).2 x hxt)
  have add : ∀ i j x t, x ∈ exactHeight h i → t ∈ U j → x ::ₘ t ∈ U (i+j) := by
    intro i j x t hx ht
    apply (hu _ _).mpr
    rw [Multiset.map_cons,Multiset.sum_cons]
    have hi : L.w x = i := ((exact_mem h i x).mp hx).1
    have hj := (hu j t).mp ht
    omega
  rw [← bicentric_card]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun p => p.toMultiset + s) ?_ ?_
  · intro p hmem
    have hm : p ∈ bicentric h (n-k) := hmem
    have ht := insert_central add avoid hm (sub k hs)
    rw [Nat.sub_add_cancel hkn] at ht
    exact mem_filter.mpr ⟨ht,hp p hm⟩
  · intro p h₁ q h₂ he
    exact (insertion_injective avoid (show p ∈ bicentric h (n-k) from h₁) hs
      (show q ∈ bicentric h (n-k) from h₂) hs he).1

theorem event_count (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (Q : (Σ h, CentralType h) → Prop)
    (hq : ∀ h, k≤h → ∃ s ∈ root (layer h).low k, ∀ p ∈ bicentric h (n-k),
      Q ⟨h+1,p.toMultiset+s⟩) :
    bt bHeight (n-k) k ≤ (((centralTrees n).filter Q).card:ℝ) := by
  have indicator {α : Type} (A : Finset α) (P : α → Prop) :
      (((A.filter P).card):ℝ) = ∑ x ∈ A, if P x then (1:ℝ) else 0 := by
    rw [← sum_filter]; simp
  rw [indicator, centralTrees, sum_sigma, sum_range_succ']
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun i _ => by split <;> norm_num)
  unfold bt
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (s := (range (n-k+1)).filter (k ≤ ·)) ?_ ?_)
  · apply sum_le_sum
    intro h hh
    obtain ⟨s,hs,hp⟩ := hq h (mem_filter.mp hh).2
    have he := event_level n k h hkn s hs (fun x => Q ⟨h+1,x⟩) hp
    rw [indicator] at he
    exact he
  · intro h hh
    have := mem_range.mp (mem_filter.mp hh).1
    exact mem_range.mpr (by omega)
  · intro h _ _
    exact sum_nonneg fun i _ => by split <;> norm_num
end Walsh.Code
