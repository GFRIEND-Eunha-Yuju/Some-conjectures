import PositiveSaturatedTensor

open scoped TensorProduct
namespace Positive

variable {F U : Type} [Field F] [CommRing U] {k : ℕ}

theorem tensor_lift (φ : (F ⊗[ℤ] U) →+* F)
    (h : ∀ c, φ ((Algebra.TensorProduct.includeLeft : F →ₐ[ℤ] F ⊗[ℤ] U) c) = c) :
    φ = tensorEval (φ.comp
      (Algebra.TensorProduct.includeRight : U →ₐ[ℤ] F ⊗[ℤ] U).toRingHom) := by
  apply RingHom.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul c u =>
    have he : c ⊗ₜ[ℤ] u =
        (Algebra.TensorProduct.includeLeft : F →ₐ[ℤ] F ⊗[ℤ] U) c *
        (Algebra.TensorProduct.includeRight : U →ₐ[ℤ] F ⊗[ℤ] U) u := by
      rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [tensorEval_tmul, he, map_mul, h]
    <;> rfl

theorem ringHom_ext_generators (l : Fin k → U) (hl : Subring.closure (Set.range l) = ⊤)
    (ψ ψ' : U →+* F) (h : ∀ j, ψ (l j) = ψ' (l j)) : ψ = ψ' := by
  apply RingHom.ext
  intro u
  have hu : u ∈ Subring.closure (Set.range l) := by rw [hl]; trivial
  induction hu using Subring.closure_induction with
  | mem u hu =>
    obtain ⟨j,rfl⟩ := hu
    exact h j
  | zero => rw [map_zero, map_zero]
  | one => rw [map_one, map_one]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | neg a _ ha => rw [map_neg, map_neg, ha]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]

#print axioms tensor_lift
#print axioms ringHom_ext_generators
end Positive
