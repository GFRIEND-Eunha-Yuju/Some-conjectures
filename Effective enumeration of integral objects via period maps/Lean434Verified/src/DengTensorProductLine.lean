import DengTensorAlternating
import DengTensorFlatten
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # The tensor product of determinant lines in the flattened tensor power

Apply the alternating inclusion of each exterior power, include its slots in the
ambient vector space, then undo `group`. Only the dimension calculation requires
that each degree be the rank of its subspace. The family and individual sets of
slots may be empty, and the subspaces need not form a direct sum.
-/

noncomputable section
open Module PiTensorProduct
namespace Positive.Active.Deng.TensorBlocks

variable {ι : Type*}

/-- Linear left inverses on the factors tensor to a left inverse on the product. -/
private theorem piMap_injective {X Y : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    (f : ∀ i, X i →ₗ[ℂ] Y i) (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (PiTensorProduct.map f) := by
  choose g hg using fun i ↦ (f i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hf i))
  have h : (PiTensorProduct.map g).comp (PiTensorProduct.map f) = LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    simp only [hg, PiTensorProduct.map_id]
  exact Function.LeftInverse.injective (g := PiTensorProduct.map g) (fun x ↦ DFunLike.congr_fun h x)

variable [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (r : ι → ℕ) (U : ι → Submodule ℂ V)

/-- The product of the block inclusions, flattened in the slot order of `group`. -/
def detInclusion :
    PiTensorProduct ℂ (fun i ↦ ↥(⋀[ℂ]^(r i) ↥(U i))) →ₗ[ℂ] Flat r V :=
  (group r V).symm.toLinearMap.comp (PiTensorProduct.map fun i ↦
    (PiTensorProduct.map (fun _ : Fin (r i) ↦ (U i).subtype)).comp
      (TensorAlt.exteriorToTensor (U i) (r i)))

/-- Injectivity does not require top degree or a choice of bases. -/
theorem detInclusion_injective : Function.Injective (detInclusion r U) := by
  rw [detInclusion, LinearMap.coe_comp]
  refine (group r V).symm.injective.comp (piMap_injective _ fun i ↦ ?_)
  exact TensorAlt.map_exteriorToTensor_injective (r i) (U i).subtype_injective

variable {r U}

/-- Each decomposable wedge gives the unnormalized alternating tensor in its block. -/
theorem detInclusion_tprod_ιMulti (v : ∀ i, Fin (r i) → U i) :
    detInclusion r U (tprod ℂ (fun i ↦ exteriorPower.ιMulti ℂ (r i) (v i))) =
      (group r V).symm (tprod ℂ (fun i ↦
        TensorAlt.altTensor V (r i) (fun j ↦ (v i j).val))) := by
  simp only [detInclusion, LinearMap.comp_apply, LinearEquiv.coe_coe, PiTensorProduct.map_tprod,
    TensorAlt.exteriorToTensor_ιMulti, TensorAlt.map_altTensor]
  rfl

/-- The image of the tensor of top basis wedges, in ambient coordinates. -/
theorem detInclusion_tprod_basis (b : ∀ i, Basis (Fin (r i)) ℂ (U i)) :
    detInclusion r U (tprod ℂ (fun i ↦ exteriorPower.ιMulti ℂ (r i) (b i))) =
      (group r V).symm (tprod ℂ (fun i ↦
        TensorAlt.altTensor V (r i) (fun j ↦ (b i j).val))) :=
  detInclusion_tprod_ιMulti (r := r) (U := U) (fun i ↦ b i)

/-- Each top exterior basis is indexed by the unique full subset of its slots. -/
theorem finrank_range_detInclusion (b : ∀ i, Basis (Fin (r i)) ℂ (U i)) :
    finrank ℂ (LinearMap.range (detInclusion r U)) = 1 := by
  classical
  rw [LinearMap.finrank_range_of_inj (detInclusion_injective r U),
    Module.finrank_eq_card_basis (Basis.piTensorProduct (fun i ↦ (b i).exteriorPower (r i))),
    Fintype.card_pi]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin, Nat.choose_self]

end Positive.Active.Deng.TensorBlocks
end
