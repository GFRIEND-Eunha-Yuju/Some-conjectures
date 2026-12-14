import Mathlib

/-! Passage from a splitting over the centre to one matrix quotient
of the rational base change for each embedding of the centre. -/

open scoped TensorProduct
namespace Q473.ModelBridge

theorem divisionCentre (D : Type) [DivisionRing D] [CharZero D] [FiniteDimensional ℚ D] :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F D)
      (_ : FiniteDimensional F D), Algebra.IsCentral F D := by
  have hF : FiniteDimensional ℚ ↥(Subring.center D) :=
    Module.Finite.left ℚ ↥(Subring.center D) D
  refine ⟨↥(Subring.center D), inferInstance, NumberField.of_module_finite ℚ _,
    inferInstance, Module.Finite.right ℚ ↥(Subring.center D) D, ?_⟩
  exact ⟨fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- The universal map from the rational base change to a single split
factor is onto. The centre acts through the prescribed embedding. -/
theorem divisionComponent (F D L : Type) [Field F] [NumberField F]
    [DivisionRing D] [CharZero D] [Algebra F D] [Field L] [CharZero L] [IsAlgClosed L]
    (s : ℕ) (split : ∀ [Algebra F L],
      Nonempty ((L ⊗[F] D) ≃ₐ[L] Matrix (Fin s) (Fin s) L)) (σ : F →ₐ[ℚ] L) :
    ∃ g : (L ⊗[ℚ] D) →ₐ[L] Matrix (Fin s) (Fin s) L, Function.Surjective g ∧
      ∀ a : F, g (1 ⊗ₜ[ℚ] algebraMap F D a) = algebraMap L _ (σ a) := by
  let : Algebra F L := σ.toRingHom.toAlgebra
  obtain ⟨e⟩ := split
  let p := (AlgHom.liftEquiv F L D _).symm e.toAlgHom
  refine ⟨AlgHom.liftEquiv ℚ L D _ (p.restrictScalars ℚ), ?_, ?_⟩
  · intro y
    obtain ⟨w, rfl⟩ := e.surjective y
    induction w with
    | tmul c d =>
      refine ⟨c ⊗ₜ[ℚ] d, ?_⟩
      rw [AlgHom.liftEquiv_tmul]
      change c • e (1 ⊗ₜ[F] d) = e _
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, by rw [map_add, map_add, hu, hv]⟩
  · intro a
    rw [AlgHom.liftEquiv_tmul, one_smul]
    exact p.commutes a

/-- Use the difference of two distinct embeddings to send a common
element to one in the first quotient and zero in the second. -/
theorem divisionSeparate {F D L T : Type} [Field F] [NumberField F]
    [DivisionRing D] [CharZero D] [Algebra F D] [Field L] [CharZero L]
    [Ring T] [Algebra L T] {σ τ : F →ₐ[ℚ] L} (hne : σ ≠ τ)
    (f g : (L ⊗[ℚ] D) →ₐ[L] T)
    (hf : ∀ a : F, f (1 ⊗ₜ[ℚ] algebraMap F D a) = algebraMap L T (σ a))
    (hg : ∀ a : F, g (1 ⊗ₜ[ℚ] algebraMap F D a) = algebraMap L T (τ a)) :
    ∃ x, f x = 1 ∧ g x = 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp hne
  refine ⟨algebraMap L _ (σ a - τ a)⁻¹ *
    (1 ⊗ₜ[ℚ] algebraMap F D a - algebraMap L _ (τ a)), ?_, ?_⟩
  · rw [map_mul, map_sub, f.commutes, f.commutes, hf, ← map_sub, ← map_mul,
      inv_mul_cancel₀ (sub_ne_zero.mpr ha), map_one]
  · rw [map_mul, map_sub, g.commutes, hg, g.commutes, sub_self, mul_zero]

theorem divisionDimension (F D L : Type) [Field F] [NumberField F]
    [DivisionRing D] [CharZero D] [Algebra F D] [FiniteDimensional F D]
    [Field L] [CharZero L] {s : ℕ} (square : Module.finrank F D = s ^ 2) :
    Module.finrank L (L ⊗[ℚ] D) =
      Module.finrank L (Fin (Module.finrank ℚ F) → Matrix (Fin s) (Fin s) L) := by
  rw [Module.finrank_baseChange, ← Module.finrank_mul_finrank ℚ F D, square,
    Module.finrank_pi_fintype (R := L)
      (M := fun _ : Fin (Module.finrank ℚ F) => Matrix (Fin s) (Fin s) L)]
  simp [Module.finrank_matrix, pow_two]

end Q473.ModelBridge
