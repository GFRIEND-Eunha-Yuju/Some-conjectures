import Mathlib

namespace Bridge434.Inertia

theorem index_one_iff {G : Type*} [Group G] [Finite G] (I H : Subgroup G) (e : ℕ)
    (h : Nat.card I = e * Nat.card ↥(I ⊓ H)) : e = 1 ↔ I ≤ H := by
  constructor
  · intro he
    rw [he, one_mul] at h
    exact inf_eq_left.mp (Subgroup.eq_of_le_of_card_ge inf_le_left h.le)
  · intro hIH
    rw [inf_eq_left.mpr hIH] at h
    exact mul_right_cancel₀ (Nat.card_pos (α := ↥I)).ne'
      (h.symm.trans (one_mul _).symm)

end Bridge434.Inertia
