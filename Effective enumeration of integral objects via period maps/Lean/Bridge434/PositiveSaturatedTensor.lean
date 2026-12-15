import Mathlib

open MvPolynomial
open scoped TensorProduct
namespace Positive
noncomputable section
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {U : Type} [CommRing U] {k : ℕ}

def tensorEval (x : U →+* F) : (F ⊗[ℤ] U) →+* F :=
  (Algebra.TensorProduct.lift (AlgHom.id ℤ F) x.toIntAlgHom
    (fun _ _ => mul_comm _ _)).toRingHom

@[simp] theorem tensorEval_tmul (x : U →+* F) (c : F) (u : U) :
    tensorEval x (c ⊗ₜ[ℤ] u) = c * x u := rfl

@[simp] theorem tensorEval_left (x : U →+* F) (c : F) :
    tensorEval x ((Algebra.TensorProduct.includeLeft : F →ₐ[ℤ] F ⊗[ℤ] U) c) = c := by
  rw [Algebra.TensorProduct.includeLeft_apply, tensorEval_tmul, map_one, mul_one]

@[simp] theorem tensorEval_right (x : U →+* F) (u : U) :
    tensorEval x ((Algebra.TensorProduct.includeRight : U →ₐ[ℤ] F ⊗[ℤ] U) u) = x u := by
  rw [Algebra.TensorProduct.includeRight_apply, tensorEval_tmul, one_mul]

private theorem input_poly (l : Fin k → U) (hl : Subring.closure (Set.range l) = ⊤)
    (u : U) : ∃ p : MvPolynomial (Fin k) F, ∀ x : U →+* F,
      aeval (fun j => x (l j)) p = x u := by
  have hu : u ∈ Subring.closure (Set.range l) := by rw [hl]; trivial
  induction hu using Subring.closure_induction with
  | mem u h =>
    obtain ⟨j, rfl⟩ := h
    exact ⟨X j, fun x => by simp⟩
  | zero => exact ⟨0, fun x => by simp⟩
  | one => exact ⟨1, fun x => by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨p, hp⟩ := hu
    obtain ⟨q, hq⟩ := hv
    exact ⟨p + q, fun x => by rw [map_add, hp, hq, map_add]⟩
  | neg u _ hu =>
    obtain ⟨p, hp⟩ := hu
    exact ⟨-p, fun x => by rw [map_neg, hp, map_neg]⟩
  | mul u v _ _ hu hv =>
    obtain ⟨p, hp⟩ := hu
    obtain ⟨q, hq⟩ := hv
    exact ⟨p * q, fun x => by rw [map_mul, hp, hq, map_mul]⟩

theorem tensor_poly (l : Fin k → U) (hl : Subring.closure (Set.range l) = ⊤)
    (t : F ⊗[ℤ] U) :
    ∃ p : MvPolynomial (Fin k) F, ∀ x : U →+* F,
      aeval (fun j => x (l j)) p = tensorEval x t := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, fun x => by simp⟩
  | tmul c u =>
    obtain ⟨p, hp⟩ := input_poly (F := F) l hl u
    exact ⟨C c * p, fun x => by rw [map_mul, aeval_C, hp, tensorEval_tmul] <;> rfl⟩
  | add u v hu hv =>
    obtain ⟨p, hp⟩ := hu
    obtain ⟨q, hq⟩ := hv
    exact ⟨p + q, fun x => by rw [map_add, hp, hq, map_add]⟩

#print axioms tensorEval_left
#print axioms tensorEval_right
#print axioms tensor_poly
end
end Positive
