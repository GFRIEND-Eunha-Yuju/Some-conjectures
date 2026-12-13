import Base404
import JoinMult

namespace Q404
open Finset

theorem count_join {N K : ℕ} {α : Type} (G : Finset α) (g : α → Fin N → Fin N)
    (hi : Function.Injective g)
    (h : ∀ p ∈ G, ∃ f : Fin N → Fin N,
      (∃ σ : Equiv.Perm (Fin N), Guy.Row σ ∧ ∀ i j, i.val+1=j.val → f (σ i)=σ j) ∧
      (Finset.univ.filter (fun i => f i ≠ g p i)).card ≤ K ∧
      (∀ i, i.val+1=N → (f i).val=0)) :
    G.card ≤ Guy.A N * (N+1)^(2*K) := by
  classical
  let R := {σ : Equiv.Perm (Fin N) // Guy.Row σ}
  let succ (r : R) (x : Fin N) : Fin N :=
    if ht : (r.val.symm x).val + 1 < N then
      r.val ⟨(r.val.symm x).val + 1, ht⟩ else ⟨0, by omega⟩
  let ball (r : R) := univ.filter (fun u : Fin N → Fin N =>
    (univ.filter (fun i => u i ≠ succ r i)).card ≤ K)
  have incl : G.image g ⊆ univ.biUnion ball := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    obtain ⟨f, ⟨σ, hs, hf⟩, hd, hl⟩ := h p hp
    let r : R := ⟨σ, hs⟩
    have eq : succ r = f := by
      funext x
      obtain ⟨i, rfl⟩ := σ.surjective x
      simp only [succ, r, Equiv.symm_apply_apply]
      split
      · exact (hf _ _ rfl).symm
      · exact Fin.ext (hl _ (hs.2.1 i (by omega))).symm
    refine mem_biUnion.mpr ⟨r, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simpa only [eq, ne_comm] using hd
  calc
    G.card = (G.image g).card := (card_image_of_injective G hi).symm
    _ ≤ _ := card_le_card incl
    _ ≤ ∑ r : R, (ball r).card := card_biUnion_le
    _ ≤ ∑ _ : R, (N+1)^(2*K) := sum_le_sum fun r _ => hamming_bound (succ r) K
    _ = Guy.A N * (N+1)^(2*K) := by rw [sum_const, card_univ, smul_eq_mul]; rfl

end Q404
