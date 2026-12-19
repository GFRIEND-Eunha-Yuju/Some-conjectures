import Mathlib

namespace Positive

theorem tensor_separate {M : Type} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    {n : ℕ} (i : Fin n) {u : M} (hu : u ≠ 0) (v w : M)
    (h : PiTensorProduct.tprod ℝ (fun j : Fin n => if j = i then v else u) =
      PiTensorProduct.tprod ℝ (fun j : Fin n => if j = i then w else u)) : v = w := by
  classical
  let b := Module.finBasis ℝ M
  obtain ⟨k, hk⟩ : ∃ k, b.repr u k ≠ 0 := by
    by_contra! hz
    apply hu
    apply b.repr.injective
    rw [map_zero]
    exact Finsupp.ext hz
  apply b.repr.injective
  apply Finsupp.ext
  intro l
  let p := fun j : Fin n => if j = i then l else k
  let L := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compLinearMap
    (fun j : Fin n => b.coord (p j)))
  have coeff (x : M) :
      L (PiTensorProduct.tprod ℝ (fun j : Fin n => if j = i then x else u)) =
        b.repr x l * ∏ _j ∈ (Finset.univ.erase i), b.repr u k := by
    unfold L
    rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [p, Module.Basis.coord_apply]
    · apply Finset.prod_congr rfl
      intro j hj
      simp [p, Module.Basis.coord_apply, (Finset.mem_erase.mp hj).1]
  have he := congrArg (fun t => L t) h
  rw [coeff, coeff] at he
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun _ _ => hk) he

end Positive
