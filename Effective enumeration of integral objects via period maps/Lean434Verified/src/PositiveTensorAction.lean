import Mathlib

namespace Positive

variable {M : Type} [AddCommGroup M] [Module ℝ M]

noncomputable def tensorAction (n : ℕ) :
    (M ≃ₗ[ℝ] M) →* (TensorPower ℝ n M ≃ₗ[ℝ] TensorPower ℝ n M) where
  toFun A := PiTensorProduct.congr (fun _ : Fin n => A)
  map_one' := by
    apply LinearEquiv.ext
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r v => simp [PiTensorProduct.congr_tprod]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_mul' A B := by
    apply LinearEquiv.ext
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r v => simp [PiTensorProduct.congr_tprod, LinearEquiv.mul_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem tensorAction_tprod (n : ℕ) (A : M ≃ₗ[ℝ] M) (v : Fin n → M) :
    tensorAction n A (PiTensorProduct.tprod ℝ v) =
      PiTensorProduct.tprod ℝ (fun i => A (v i)) :=
  PiTensorProduct.congr_tprod (fun _ : Fin n => A) v

end Positive
