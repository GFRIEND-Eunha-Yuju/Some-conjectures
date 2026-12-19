import Mathlib

namespace Positive

theorem ret_projective {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {ι : Type} [Fintype ι] (b : ι → B) (d : ι → B →ₗ[A] A)
    (h : ∀ x : B, ∑ i, d i x • b i = x)
    (t : B →ₗ[A] A) (ht : t 1 = 1) :
    Module.Finite A B ∧ Module.FaithfullyFlat A B := by
  let sectionMap : B →ₗ[A] (ι → A) := LinearMap.pi d
  let projection : (ι → A) →ₗ[A] B :=
    { toFun := fun a => ∑ i, a i • b i
      map_add' := by
        intro a c
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum] }
  have split : projection.comp sectionMap = LinearMap.id := LinearMap.ext h
  refine ⟨Module.Finite.of_surjective projection (fun x => ⟨sectionMap x, h x⟩),
    (Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top A B).mpr
      ⟨Module.Flat.of_retract sectionMap projection split, ?_⟩⟩
  intro I hI
  have bound : I • (⊤ : Submodule A B) ≤ Submodule.comap t I := by
    refine Submodule.smul_le.mpr fun r hr x _ => ?_
    change t (r • x) ∈ I
    rw [map_smul, smul_eq_mul, mul_comm]
    exact I.mul_mem_left _ hr
  have one : t 1 ∈ I := bound (show (1 : B) ∈ I • (⊤ : Submodule A B) by
    rw [hI]
    exact Submodule.mem_top)
  exact (Ideal.eq_top_iff_one I).mpr (ht ▸ one)

end Positive
