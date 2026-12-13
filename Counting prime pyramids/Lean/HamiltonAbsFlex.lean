import HamiltonAbsCoverBase
import HamiltonAbsBase
namespace Q404
variable {α : Type} [DecidableEq α] {E : α → α → Prop}
def Flexible (E : α → α → Prop) (K : Finset (α × α)) (x y : α) (S : Finset α) : Prop :=
  Chain E x y S ∧ x ≠ y ∧ ∀ F : α × α → Finset α,
    Disjoint S (K.biUnion F) →
    (∀ p ∈ K, ∀ q ∈ K, p ≠ q → Disjoint (F p) (F q)) →
    (∀ p ∈ K, F p = ∅ ∨ ∃ a b, Chain E a b (F p) ∧ E p.1 a ∧ E b p.2) →
    Chain E x y (S ∪ K.biUnion F)

theorem Gadget.flex {x y t : α} {S : Finset α} (h : Gadget E x y t S)
    (ht : x ≠ t) : Flexible E {(x,y)} x t S := by
  refine ⟨h.1, ht, ?_⟩
  intro F hf _ hg
  simp only [Finset.singleton_biUnion] at hf ⊢
  rcases hg (x,y) (by simp) with h0 | ⟨a,b,hab,ha,hb⟩
  · simpa [h0] using h.1
  · exact h.2 a b _ hab ha hb hf

def Ends (K : Finset (α × α)) := K.biUnion (fun p => ({p.1,p.2} : Finset α))
theorem ends_card (K : Finset (α × α)) : (Ends K).card ≤ K.card * 2 := by
  unfold Ends
  apply Finset.card_biUnion_le.trans
  rw [← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun p _ => (Finset.card_insert_le ..).trans (by simp)
end Q404
