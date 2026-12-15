import Mathlib

open scoped TensorProduct

namespace Positive

theorem ret_crt {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Finite G]
    (p : G → (B ⊗[A] B) →ₐ[B] B)
    (h : Pairwise fun i j => IsCoprime (RingHom.ker (p i).toRingHom)
      (RingHom.ker (p j).toRingHom)) :
    Function.Surjective (fun x i => p i x) := by
  classical
  letI := Fintype.ofFinite G
  intro y
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal
    (I := fun i => RingHom.ker (p i).toRingHom) h
    (fun i => algebraMap B (B ⊗[A] B) (y i))
  refine ⟨x, funext fun i => ?_⟩
  have hi : p i (x - algebraMap B (B ⊗[A] B) (y i)) = 0 := RingHom.mem_ker.mp (hx i)
  rw [map_sub, (p i).commutes, sub_eq_zero] at hi
  exact hi

theorem ret_tensor_sum {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (x : B ⊗[A] B) :
    ∃ (ι : Type) (_ : Fintype ι) (b c : ι → B), ∑ i, b i ⊗ₜ[A] c i = x := by
  obtain ⟨k, b, c, hx⟩ := TensorProduct.exists_sum_tmul_eq x
  exact ⟨Fin k, inferInstance, b, c, hx.symm⟩

end Positive
