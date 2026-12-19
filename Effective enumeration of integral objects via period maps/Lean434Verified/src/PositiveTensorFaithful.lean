import PositiveComplexMatrix
import PositiveTensorAction
import PositiveTensorSeparate

namespace Positive
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {M : Type} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

theorem tensorAction_eq_of_fixed {n : ℕ} (hn : 0 < n) {u : M} (hu : u ≠ 0)
    {A B : M ≃ₗ[ℝ] M} (ha : A u = u) (hb : B u = u)
    (h : tensorAction n A = tensorAction n B) : A = B := by
  let i : Fin n := ⟨0,hn⟩
  apply LinearEquiv.ext
  intro v
  apply tensor_separate i hu
  have he := congrArg (fun D : TensorPower ℝ n M ≃ₗ[ℝ] TensorPower ℝ n M =>
    D (PiTensorProduct.tprod ℝ (fun j : Fin n => if j = i then v else u))) h
  change tensorAction n A _ = tensorAction n B _ at he
  rw [tensorAction_tprod,tensorAction_tprod] at he
  simpa only [apply_ite A,apply_ite B,ha,hb] using he

theorem tensorAction_injective_on {n : ℕ} (hn : 0 < n) {u : M} (hu : u ≠ 0)
    (H : Subgroup (M ≃ₗ[ℝ] M)) (hfix : ∀ A : H, A.val u = u) :
    Function.Injective ((tensorAction (M := M) n).comp H.subtype) := by
  intro A B h
  exact Subtype.ext (tensorAction_eq_of_fixed hn hu (hfix A) (hfix B) h)

def tensorComplexMatrix (n : ℕ) (H : Subgroup (M ≃ₗ[ℝ] M)) :
    H →* (Matrix (Fin (Module.finrank ℝ (TensorPower ℝ n M)))
      (Fin (Module.finrank ℝ (TensorPower ℝ n M))) ℂ)ˣ :=
  (complexMatrix (TensorPower ℝ n M)).comp ((tensorAction n).comp H.subtype)

theorem tensorComplexMatrix_injective {n : ℕ} (hn : 0 < n) {u : M} (hu : u ≠ 0)
    (H : Subgroup (M ≃ₗ[ℝ] M)) (hfix : ∀ A : H, A.val u = u) :
    Function.Injective (tensorComplexMatrix n H) :=
  (complexMatrix_injective (TensorPower ℝ n M)).comp (tensorAction_injective_on hn hu H hfix)

#print axioms tensorComplexMatrix_injective
end
end Positive
