import DengTensorAlternating
import DengTensorAltMetric
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! # Realizing a single Hodge tensor block in Deng (3.8)

The tensor product of the coordinate bases gives a linear equivalence, not just
an evaluation rule on pure tensors. Transporting the Hilbert metric along this
equivalence gives the determinant metric on normalized alternating tensors.
We keep this metric explicit: the default seminorm on `PiTensorProduct` is projective.
-/

noncomputable section
open Module
namespace Positive.Active.Deng

section Coordinates
variable {ι : Type*} [Fintype ι] (κ : ι → Type*) [∀ i, Fintype (κ i)]

/-- Coordinates indexed by a choice of one basis vector in each factor. -/
def tensorRealization :
    PiTensorProduct ℂ (fun i ↦ EuclideanSpace ℂ (κ i)) ≃ₗ[ℂ] EuclideanSpace ℂ (∀ i, κ i) :=
  (Basis.piTensorProduct (fun i ↦ PiLp.basisFun 2 ℂ (κ i))).equivFun.trans
    (WithLp.linearEquiv 2 ℂ ((∀ i, κ i) → ℂ)).symm

variable {κ}

/-- On a pure tensor the coordinate at `p` is the product of the `p i` coordinates. -/
@[simp] theorem tensorRealization_tprod (v : ∀ i, EuclideanSpace ℂ (κ i)) :
    tensorRealization κ (PiTensorProduct.tprod ℂ v) = hilbertPure v := by
  apply PiLp.ext
  intro p
  exact Basis.piTensorProduct_repr_tprod_apply (fun i ↦ PiLp.basisFun 2 ℂ (κ i)) v p

@[simp] theorem tensorRealization_symm_hilbertPure (v : ∀ i, EuclideanSpace ℂ (κ i)) :
    (tensorRealization κ).symm (hilbertPure v) = PiTensorProduct.tprod ℂ v := by
  rw [← tensorRealization_tprod, LinearEquiv.symm_apply_apply]

end Coordinates

section Alternating
variable {r : ℕ} {κ : Type*} [Fintype κ]

/-- The algebraic alternatization and the signed sum in Hilbert coordinates agree. -/
@[simp] theorem tensorRealization_altTensor (v : Fin r → EuclideanSpace ℂ κ) :
    tensorRealization (fun _ : Fin r ↦ κ) (TensorAlt.altTensor (EuclideanSpace ℂ κ) r v) =
      hilbertAlt v := by
  simp only [TensorAlt.altTensor, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, map_sum, Units.smul_def, map_zsmul,
    tensorRealization_tprod, hilbertAlt, Function.comp_def]

/-- Scale the abstract alternating map by `1 / √(r!)`, not by `1 / r!`. -/
def TensorAlt.normalizedAltTensor (V : Type*) [AddCommGroup V] [Module ℂ V] (r : ℕ) :
    AlternatingMap ℂ V (PiTensorProduct ℂ (fun _ : Fin r ↦ V)) (Fin r) :=
  (↑((Real.sqrt (r.factorial : ℝ))⁻¹) : ℂ) • TensorAlt.altTensor V r

@[simp] theorem tensorRealization_normalizedAltTensor (v : Fin r → EuclideanSpace ℂ κ) :
    tensorRealization (fun _ : Fin r ↦ κ)
      (TensorAlt.normalizedAltTensor (EuclideanSpace ℂ κ) r v) = normalizedHilbertAlt v := by
  rw [TensorAlt.normalizedAltTensor, AlternatingMap.smul_apply, map_smul,
    tensorRealization_altTensor, Complex.coe_smul, normalizedHilbertAlt]

end Alternating

section Metric
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]

/-- The product Hermitian pairing on the whole abstract tensor product. -/
def tensorHilbertInner (x y : PiTensorProduct ℂ (fun i ↦ EuclideanSpace ℂ (κ i))) : ℂ :=
  inner ℂ (tensorRealization κ x) (tensorRealization κ y)

variable (κ) in
/-- The pullback is positive definite because the realization is injective.
This is data, not an instance overriding the projective seminorm. -/
@[instance_reducible] def tensorHilbertCore :
    InnerProductSpace.Core ℂ (PiTensorProduct ℂ (fun i ↦ EuclideanSpace ℂ (κ i))) where
  inner := tensorHilbertInner
  conj_inner_symm x y := inner_conj_symm (tensorRealization κ x) (tensorRealization κ y)
  re_inner_nonneg x := inner_self_nonneg
  add_left x y z := by simp only [tensorHilbertInner, map_add, inner_add_left]
  smul_left x y c := by simp only [tensorHilbertInner, map_smul, inner_smul_left]
  definite x hx := (tensorRealization κ).map_eq_zero_iff.mp (inner_self_eq_zero.mp hx)

@[simp] theorem tensorHilbertCore_inner
    (x y : PiTensorProduct ℂ (fun i ↦ EuclideanSpace ℂ (κ i))) :
    (tensorHilbertCore κ).inner x y = tensorHilbertInner x y := rfl

/-- The Hilbert norm pulled back from multi-index coordinates. -/
def tensorHilbertNorm (x : PiTensorProduct ℂ (fun i ↦ EuclideanSpace ℂ (κ i))) : ℝ :=
  ‖tensorRealization κ x‖

@[simp] theorem tensorHilbertNorm_eq_zero_iff
    (x : PiTensorProduct ℂ (fun i ↦ EuclideanSpace ℂ (κ i))) :
    tensorHilbertNorm x = 0 ↔ x = 0 := by
  rw [tensorHilbertNorm, norm_eq_zero, LinearEquiv.map_eq_zero_iff]

theorem tensorHilbertNorm_sq_eq_re_inner
    (x : PiTensorProduct ℂ (fun i ↦ EuclideanSpace ℂ (κ i))) :
    tensorHilbertNorm x ^ 2 = (tensorHilbertInner x x).re := by
  rw [tensorHilbertNorm, norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, tensorHilbertInner]

/-- The pairing factors on pure tensors, even for factors of different dimensions. -/
theorem tensorHilbertInner_tprod (v w : ∀ i, EuclideanSpace ℂ (κ i)) :
    tensorHilbertInner (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
      ∏ i, inner ℂ (v i) (w i) := by
  rw [tensorHilbertInner, tensorRealization_tprod, tensorRealization_tprod, inner_hilbertPure]

theorem tensorHilbertNorm_tprod (v : ∀ i, EuclideanSpace ℂ (κ i)) :
    tensorHilbertNorm (PiTensorProduct.tprod ℂ v) = ∏ i, ‖v i‖ := by
  rw [tensorHilbertNorm, tensorRealization_tprod, norm_hilbertPure]

end Metric

namespace TensorAlt
variable {r : ℕ} {κ : Type*} [Fintype κ]

/-- The unnormalized alternating tensors retain the factor `r!`. -/
theorem inner_altTensor (v w : Fin r → EuclideanSpace ℂ κ) :
    tensorHilbertInner (altTensor (EuclideanSpace ℂ κ) r v) (altTensor (EuclideanSpace ℂ κ) r w) =
      (r.factorial : ℂ) * (Matrix.of fun i j ↦ inner ℂ (v i) (w j)).det := by
  rw [tensorHilbertInner, tensorRealization_altTensor, tensorRealization_altTensor,
    inner_hilbertAlt]

theorem norm_sq_altTensor (v : Fin r → EuclideanSpace ℂ κ) :
    tensorHilbertNorm (altTensor (EuclideanSpace ℂ κ) r v) ^ 2 =
      (r.factorial : ℝ) * (Matrix.gram ℂ v).det.re := by
  rw [tensorHilbertNorm, tensorRealization_altTensor, norm_sq_hilbertAlt]

/-- The mixed Gram determinant on the abstract tensor power. -/
theorem inner_normalizedAltTensor (v w : Fin r → EuclideanSpace ℂ κ) :
    tensorHilbertInner (normalizedAltTensor (EuclideanSpace ℂ κ) r v)
      (normalizedAltTensor (EuclideanSpace ℂ κ) r w) =
        (Matrix.of fun i j ↦ inner ℂ (v i) (w j)).det := by
  rw [tensorHilbertInner, tensorRealization_normalizedAltTensor,
    tensorRealization_normalizedAltTensor, inner_normalizedHilbertAlt]

/-- The normalized squared Hilbert norm is the real part of the Gram determinant. -/
theorem norm_sq_normalizedAltTensor (v : Fin r → EuclideanSpace ℂ κ) :
    tensorHilbertNorm (normalizedAltTensor (EuclideanSpace ℂ κ) r v) ^ 2 =
      (Matrix.gram ℂ v).det.re := by
  rw [tensorHilbertNorm, tensorRealization_normalizedAltTensor, norm_sq_normalizedHilbertAlt]

end TensorAlt
end Positive.Active.Deng
end
