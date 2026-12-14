import Q473.DepthBridge.ActualFamily

/-! Rationalization of the order fixed by an arbitrary intermediate field. -/

namespace Q473.DepthBridge

open Q473.ModelBridge Q473.Variety Q473.PrimeBridge
open scoped TensorProduct

/-- Localize the underlying module at the positive integers. The tensor product
also carries the multiplication of the order, which may be noncommutative. -/
theorem rational_order (R : Type) [Ring R]
    (h : Module.Free ℤ R ∧ Module.Finite ℤ R) :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ A) (f : R →+* A),
      Function.Injective f ∧ (∀ x : A, ∃ n : ℕ, 0 < n ∧ ∃ r : R, f r = n • x) ∧
      FiniteDimensional ℚ A ∧ Module.Free ℤ R ∧ Module.Finite ℤ R := by
  obtain ⟨hfree, hfinite⟩ := h
  let f : R →ₐ[ℤ] ℚ ⊗[ℤ] R := Algebra.TensorProduct.includeRight
  have hinj : Function.Injective f :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective ℤ ℚ)
  refine ⟨ℚ ⊗[ℤ] R, inferInstance, inferInstance, f.toRingHom, hinj, ?_,
    Module.Finite.base_change ℤ ℚ R, hfree, hfinite⟩
  intro x
  obtain ⟨⟨r, d⟩, hd⟩ :=
    IsLocalizedModule.surj (Submonoid.pos ℤ) (TensorProduct.mk ℤ ℚ R 1) x
  have hp : (0 : ℤ) < d.val := d.property
  refine ⟨d.val.toNat, by omega, r, ?_⟩
  rw [← natCast_zsmul, Int.toNat_of_nonneg hp.le]
  exact hd.symm

/-- Restrict the faithful integral action to the fixed endomorphisms and then
embed this order in its finite-dimensional rational algebra. -/
theorem fixedRational (actions : IntegralProductActions) {K : Type} [Field K] [NumberField K]
    (X : AbelianVariety K) (F : IntermediateField K (AlgebraicClosure K)) :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ A) (f : ↥(fixedEndRing X F) →+* A),
      Function.Injective f ∧
      (∀ x : A, ∃ n : ℕ, 0 < n ∧ ∃ r : ↥(fixedEndRing X F), f r = n • x) ∧
      FiniteDimensional ℚ A ∧ Module.Free ℤ ↥(fixedEndRing X F) ∧
      Module.Finite ℤ ↥(fixedEndRing X F) := by
  obtain ⟨ρ, hρ⟩ := actions X
  have hle : fixedEndRing X F ≤ geometricEndRing X := fun _ h => h.1
  apply rational_order ↥(fixedEndRing X F)
  apply endomorphismOrder_free_finite (ρ.comp (Subring.inclusion hle))
  intro f g h
  exact Subtype.ext (congrArg (fun x : ↥(geometricEndRing X) => x.val) (hρ h))

end Q473.DepthBridge
