import Mathlib

namespace Positive

theorem ret_trace {A B G : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [Fintype G] (σ : G →* (B ≃ₐ[A] B))
    (hinj : Function.Injective (algebraMap A B))
    (hfix : ∀ x : B, (∀ g, σ g x = x) → ∃ a : A, algebraMap A B a = x)
    (hu : IsUnit (Fintype.card G : A)) :
    (∃ t : B →ₗ[A] A, ∀ x, algebraMap A B (t x) = ∑ g, σ g x) ∧
      ∃ s : B →ₗ[A] A, s 1 = 1 := by
  classical
  have descent : ∀ x : B, ∃ a : A, algebraMap A B a = ∑ g, σ g x := by
    intro x
    apply hfix
    intro h
    rw [map_sum]
    calc
      ∑ g, σ h (σ g x) = ∑ g, σ (h * g) x := by
        apply Finset.sum_congr rfl
        intro g _
        rw [map_mul]
        rfl
      _ = ∑ g, σ g x := Equiv.sum_comp (Equiv.mulLeft h) (fun g => σ g x)
  choose f hf using descent
  let t : B →ₗ[A] A :=
    { toFun := f
      map_add' := by
        intro x y
        apply hinj
        simp only [hf, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        change f (a • x) = a * f x
        apply hinj
        rw [hf, map_mul, hf, Algebra.smul_def, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        rw [map_mul, (σ g).commutes] }
  have ht : t 1 = (Fintype.card G : A) := by
    apply hinj
    change algebraMap A B (f 1) = _
    simp [hf]
  obtain ⟨a, ha⟩ := hu.exists_left_inv
  refine ⟨⟨t, hf⟩, a • t, ?_⟩
  change a * t 1 = 1
  rw [ht, ha]

end Positive

