import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-! # The single determinant block following Deng (3.8)

On a complex fibre, the unnormalized signed tensor sum embeds the exterior power
in the ordinary tensor power. The quotient back to the exterior power multiplies
by `r!`. This is an algebraic statement, not a claim about metric normalization.
-/

noncomputable section
open Module Submodule
namespace Positive.Active.Deng.TensorAlt

variable (V : Type*) [AddCommGroup V] [Module ℂ V] (r : ℕ)

/-- The signed sum of pure tensors, with no factorial denominator. -/
def altTensor : AlternatingMap ℂ V (PiTensorProduct ℂ (fun _ : Fin r ↦ V)) (Fin r) :=
  MultilinearMap.alternatization (PiTensorProduct.tprod ℂ)

/-- Mathlib's canonical map, with the tensor product indexed by the slots of this block. -/
abbrev exteriorToTensor : (⋀[ℂ]^r V) →ₗ[ℂ] PiTensorProduct ℂ (fun _ : Fin r ↦ V) :=
  exteriorPower.toTensorPower ℂ V r

/-- The quotient sending a pure tensor to the wedge in the same order. -/
def tensorToExterior : PiTensorProduct ℂ (fun _ : Fin r ↦ V) →ₗ[ℂ] (⋀[ℂ]^r V) :=
  PiTensorProduct.lift (exteriorPower.ιMulti ℂ r (M := V)).toMultilinearMap

variable {V r} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The image of a decomposable wedge is the actual alternating tensor. -/
theorem exteriorToTensor_ιMulti (v : Fin r → V) :
    exteriorToTensor V r (exteriorPower.ιMulti ℂ r v) = altTensor V r v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (altTensor V r) v

/-- Testing the tensor against an alternating map counts each term with the same sign. -/
theorem lift_altTensor (a : AlternatingMap ℂ V W (Fin r)) (v : Fin r → V) :
    PiTensorProduct.lift a.toMultilinearMap (altTensor V r v) = (r.factorial : ℂ) • a v := by
  rw [altTensor, ← LinearMap.compAlternatingMap_apply,
    ← LinearMap.compMultilinearMap_alternatization, ← PiTensorProduct.lift_symm,
    LinearEquiv.symm_apply_apply, AlternatingMap.coe_alternatization,
    Fintype.card_fin, AlternatingMap.smul_apply, Nat.cast_smul_eq_nsmul]

/-- The quotient formula on the entire exterior power, not just on pure wedges. -/
theorem tensorToExterior_exteriorToTensor (x : ⋀[ℂ]^r V) :
    tensorToExterior V r (exteriorToTensor V r x) = (r.factorial : ℂ) • x := by
  suffices h : (tensorToExterior V r).comp (exteriorToTensor V r) =
      (r.factorial : ℂ) • LinearMap.id from DFunLike.congr_fun h x
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, exteriorToTensor_ιMulti,
    tensorToExterior, lift_altTensor, LinearMap.smul_apply, LinearMap.id_apply]

variable (V r) in
/-- Division by the factorial gives a left inverse, also in degree zero. -/
theorem exteriorToTensor_injective : Function.Injective (exteriorToTensor V r) := by
  have hn : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  refine Function.LeftInverse.injective
    (g := fun t ↦ (r.factorial : ℂ)⁻¹ • tensorToExterior V r t) ?_
  intro x
  simp only [tensorToExterior_exteriorToTensor, inv_smul_smul₀ hn]

/-- Applying a linear map in every slot commutes with the alternating sum. -/
theorem map_altTensor (f : V →ₗ[ℂ] W) (v : Fin r → V) :
    PiTensorProduct.map (fun _ : Fin r ↦ f) (altTensor V r v) = altTensor W r (f ∘ v) := by
  simp only [altTensor, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    map_sum, Units.smul_def, map_zsmul, PiTensorProduct.map_tprod, Function.comp_apply]

/-- The naturality square for arbitrary linear maps and all exterior tensors. -/
theorem exteriorToTensor_natural (r : ℕ) (f : V →ₗ[ℂ] W) :
    (PiTensorProduct.map (fun _ : Fin r ↦ f)).comp (exteriorToTensor V r) =
      (exteriorToTensor W r).comp (exteriorPower.map r f) := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    exteriorToTensor_ιMulti, exteriorPower.map_apply_ιMulti, map_altTensor]

/-- Pointwise form of naturality. -/
theorem map_exteriorToTensor (f : V →ₗ[ℂ] W) (x : ⋀[ℂ]^r V) :
    PiTensorProduct.map (fun _ : Fin r ↦ f) (exteriorToTensor V r x) =
      exteriorToTensor W r (exteriorPower.map r f x) :=
  DFunLike.congr_fun (exteriorToTensor_natural r f) x

/-- The composite into the tensor power of an ambient fibre is still injective. -/
theorem map_exteriorToTensor_injective (r : ℕ) {f : V →ₗ[ℂ] W} (hf : Function.Injective f) :
    Function.Injective ((PiTensorProduct.map (fun _ : Fin r ↦ f)).comp (exteriorToTensor V r)) := by
  rw [exteriorToTensor_natural]
  exact (exteriorToTensor_injective W r).comp (exteriorPower.map_injective_field hf)

/-- The determinant functional detects the alternating tensor of the basis. -/
theorem altTensor_basis_ne_zero (b : Basis (Fin r) ℂ V) : altTensor V r b ≠ 0 := by
  intro h
  have e := lift_altTensor b.det b
  rw [h, map_zero, b.det_self, smul_eq_mul, mul_one] at e
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r) e.symm

/-- Coordinates with respect to the top tensor of `b`, including dependent families. -/
theorem altTensor_eq_det_smul (b : Basis (Fin r) ℂ V) (v : Fin r → V) :
    altTensor V r v = b.det v • altTensor V r b := by
  let g := (LinearMap.toSpanSingleton ℂ _ (altTensor V r b)).compAlternatingMap b.det
  suffices he : altTensor V r = g from DFunLike.congr_fun he v
  refine b.ext_alternating fun i hi ↦ ?_
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
  change altTensor V r (b ∘ σ) = g (b ∘ σ)
  rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
  simp only [g, LinearMap.compAlternatingMap_apply, LinearMap.toSpanSingleton_apply,
    b.det_self, one_smul]

/-- The change-of-basis character is the determinant of the columns of `c` in `b`. -/
theorem altTensor_changeBasis (b c : Basis (Fin r) ℂ V) :
    altTensor V r c = b.det c • altTensor V r b :=
  altTensor_eq_det_smul b c

/-- A simultaneous endomorphism acts by its determinant, even when singular. -/
theorem map_altTensor_basis (f : V →ₗ[ℂ] V) (b : Basis (Fin r) ℂ V) :
    PiTensorProduct.map (fun _ : Fin r ↦ f) (altTensor V r b) =
      LinearMap.det f • altTensor V r b := by
  rw [map_altTensor, altTensor_eq_det_smul b (f ∘ b), b.det_comp, b.det_self, mul_one]

/-- In top degree the image is precisely the line generated by any basis tensor. -/
theorem range_exteriorToTensor (b : Basis (Fin r) ℂ V) :
    LinearMap.range (exteriorToTensor V r) = ℂ ∙ altTensor V r b := by
  apply le_antisymm
  · rw [LinearMap.range_eq_map, ← exteriorPower.ιMulti_span ℂ r V, Submodule.map_span,
      ← Set.range_comp, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_span_singleton.mpr
      ⟨b.det v, (altTensor_eq_det_smul b v).symm.trans (exteriorToTensor_ιMulti v).symm⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨exteriorPower.ιMulti ℂ r b, exteriorToTensor_ιMulti b⟩

variable (V) in
/-- The actual determinant image in the tensor product has complex dimension one. -/
theorem finrank_range_exteriorToTensor [FiniteDimensional ℂ V] :
    finrank ℂ (LinearMap.range (exteriorToTensor V (finrank ℂ V))) = 1 := by
  rw [range_exteriorToTensor (Module.finBasis ℂ V)]
  exact finrank_span_singleton (altTensor_basis_ne_zero (Module.finBasis ℂ V))

end Positive.Active.Deng.TensorAlt
end
