import Mathlib

namespace Q478.External

theorem positive_orthogonal_card {K W : Type*} [Field K] {n : ℕ}
    (a b : W → Fin n → K)
    (hd : ∀ w, ∑ i, a w i * b w i = 1)
    (ho : ∀ w v, w ≠ v → ∑ i, a w i * b v i = 0) :
    Finite W ∧ Nat.card W ≤ n := by
  classical
  let ev (w : W) : (Fin n → K) →ₗ[K] K :=
    { toFun := fun x => ∑ i, a w i * x i
      map_add' := by
        intro x y
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _ }
  have h : LinearIndependent K b := by
    refine linearIndependent_iff'.mpr fun s c he w hw => ?_
    have eq := congrArg (ev w) he
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem w hw] at eq
    · rw [map_smul, show ev w (b w) = 1 from hd w, smul_eq_mul, mul_one] at eq
      exact eq
    · intro v _ hne
      rw [map_smul, show ev w (b v) = 0 from ho w v hne.symm, smul_zero]
  letI := h.finite
  letI := Fintype.ofFinite W
  exact ⟨inferInstance, by simpa only [Nat.card_eq_fintype_card, Module.finrank_pi,
    Fintype.card_fin] using h.fintype_card_le_finrank⟩

theorem positive_orthogonal_bound {K W : Type*} [Field K] {n : ℕ}
    (S : Set W) (a b : S → Fin n → K)
    (hd : ∀ w, ∑ i, a w i * b w i = 1)
    (ho : ∀ w v, w ≠ v → ∑ i, a w i * b v i = 0) :
    S.Finite ∧ S.ncard ≤ n := by
  obtain ⟨h, hn⟩ := positive_orthogonal_card a b hd ho
  exact ⟨Set.finite_coe_iff.mp h, by simpa only [Nat.card_coe_set_eq] using hn⟩

theorem positive_orthogonal_bound_of_mem {K W : Type*} [Field K] {n : ℕ}
    (S : Set W) (a b : W → Fin n → K)
    (hd : ∀ w ∈ S, ∑ i, a w i * b w i = 1)
    (ho : ∀ w ∈ S, ∀ v ∈ S, w ≠ v → ∑ i, a w i * b v i = 0) :
    S.Finite ∧ S.ncard ≤ n :=
  positive_orthogonal_bound S (fun w => a w.val) (fun w => b w.val)
    (fun w => hd w.val w.property)
    (fun w v h => ho w.val w.property v.val v.property (fun e => h (Subtype.ext e)))

#print axioms positive_orthogonal_bound
#print axioms positive_orthogonal_bound_of_mem
end Q478.External
