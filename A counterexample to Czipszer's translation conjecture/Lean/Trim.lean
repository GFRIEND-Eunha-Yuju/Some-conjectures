import Base
namespace Cz
open Finset

def possible (n d : ℕ) : Prop :=
  ∃ A : Finset ℤ, A.card = n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → n ≤ r A k + d

theorem exists_d (n : ℕ) : ∃ d, possible n d := by
  refine ⟨n, (range n).image (fun x : ℕ => (x : ℤ)), ?_, by intros; omega⟩
  rw [card_image_of_injective _ Nat.cast_injective, card_range]

open Classical in
noncomputable def M (n : ℕ) := Nat.find (exists_d n)

theorem attains (n : ℕ) : possible n (M n) := by
  classical
  exact Nat.find_spec (exists_d n)

theorem upper {n d : ℕ} (h : possible n d) : M n ≤ d := by
  classical
  exact Nat.find_min' (exists_d n) h

theorem trim {m n d : ℕ} (hm : possible m d) (hn : n ≤ m) : possible n d := by
  induction m, hn using Nat.le_induction with
  | base => exact hm
  | succ m h ih =>
    apply ih
    obtain ⟨A,hA,ha⟩ := hm
    have hne : A.Nonempty := card_pos.mp (by omega)
    let x := A.min' hne
    have hx : x ∈ A := min'_mem _ _
    refine ⟨A.erase x, by rw [card_erase_of_mem hx,hA]; omega, ?_⟩
    intro k hk hkm
    have sub : (A.filter fun a => a + (k : ℤ) ∈ A) ⊆
        insert x ((A.erase x).filter fun a => a + (k : ℤ) ∈ A.erase x) := by
      intro a h
      obtain ⟨ha,ha'⟩ := mem_filter.mp h
      by_cases he : a = x
      · exact mem_insert.mpr (.inl he)
      have hxa : x ≤ a := min'_le _ _ ha
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨he,ha⟩,
        mem_erase.mpr ⟨by omega,ha'⟩⟩))
    have hc : r A k ≤ r (A.erase x) k + 1 :=
      (card_le_card sub).trans (card_insert_le ..)
    specialize ha k hk (by omega)
    omega
end Cz

