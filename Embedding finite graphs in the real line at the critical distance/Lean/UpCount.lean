import Mathlib

namespace Q400
open Finset

private theorem blockCount {p q : ℕ} (hp : 2*q < p) (x : ℤ) :
    q ≤ (univ.filter (fun j : Fin p => (x - (j.val : ℤ)) % (p : ℤ) < (q : ℤ))).card := by
  let f : Fin q → Fin p := fun k =>
    ⟨((x - (k.val : ℤ)) % (p : ℤ)).toNat, by
      have := Int.emod_lt_of_pos (x - (k.val : ℤ)) (show 0 < (p : ℤ) by omega)
      omega⟩
  have hf (k : Fin q) : (x - ((f k).val : ℤ)) % (p : ℤ) = (k.val : ℤ) := by
    have h : ((f k).val : ℤ) = (x - (k.val : ℤ)) % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    rw [h, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, sub_sub_cancel,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have hinj : Function.Injective f := by
    intro a b h
    have e := hf a
    rw [h, hf b] at e
    exact Fin.ext (by omega)
  calc
    q = (univ.image f).card := by rw [card_image_of_injective _ hinj]; simp
    _ ≤ _ := card_le_card (by
      intro a ha
      obtain ⟨k, _, rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_univ _, by rw [hf]; omega⟩)

theorem saturated {p q : ℕ} (hp : 2*q < p) (hq : 0 < q) (c : Fin p → ℤ)
    (hc : ∀ j : Fin p, (Finset.univ.filter (fun i => (c i - (j.val : ℤ)) % (p : ℤ) < (q : ℤ))).card ≤ q)
    (j : Fin p) :
    (Finset.univ.filter (fun i => (c i - (j.val : ℤ)) % (p : ℤ) < (q : ℤ))).card = q := by
  by_contra h
  have hlt := lt_of_le_of_ne (hc j) h
  have hsum := Finset.sum_lt_sum (s := (univ : Finset (Fin p)))
    (fun k _ => hc k) ⟨j, mem_univ _, hlt⟩
  have hlow := Finset.sum_le_sum (s := (univ : Finset (Fin p)))
    (fun i _ => blockCount (q := q) hp (c i))
  simp only [Finset.card_filter] at hsum hlow
  rw [Finset.sum_comm] at hsum
  exact (not_lt_of_ge hlow) hsum

end Q400

