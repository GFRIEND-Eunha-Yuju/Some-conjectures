import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Flattening the determinant blocks of a tensor power

For a family of finite sets of slots, the tensor of their tensor powers is the
single tensor power indexed by the dependent sum. The construction uses bases,
but its action on pure tensors and its naturality are basis independent.
No nonempty assumption is imposed on the family or any individual block. -/
noncomputable section
open Module PiTensorProduct
namespace Positive.Active.Deng.TensorBlocks

variable {ι : Type*} [Fintype ι] (r : ι → ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]

abbrev Slots := Σ i, Fin (r i)
abbrev Flat := PiTensorProduct ℂ (fun _ : Slots r ↦ V)
abbrev Row (i : ι) := PiTensorProduct ℂ (fun _ : Fin (r i) ↦ V)
abbrev Grouped := PiTensorProduct ℂ (Row r V)

private theorem repr_eq {α β X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (b : Basis α ℂ X) (c : Basis β ℂ Y) (e : α ≃ β)
    (x : X) (j : β) : c.repr (b.equiv c e x) j = b.repr x (e.symm j) := by
  have h : (c.coord j).comp (b.equiv c e).toLinearMap = b.coord (e.symm j) := by
    classical
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equiv_apply, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, ← Equiv.eq_symm_apply]
  exact DFunLike.congr_fun h x

/-- Group the factors, without changing their order within a block. -/
def group : Flat r V ≃ₗ[ℂ] Grouped r V :=
  let b := Basis.ofVectorSpace ℂ V
  (Basis.piTensorProduct (fun _ : Slots r ↦ b)).equiv
    (Basis.piTensorProduct (fun i : ι ↦ Basis.piTensorProduct (fun _ : Fin (r i) ↦ b)))
    (Equiv.piCurry (fun i (_ : Fin (r i)) ↦ _))

variable {r V}

theorem group_tprod (x : Slots r → V) :
    group r V (tprod ℂ x) = tprod ℂ (fun i ↦ tprod ℂ (fun j : Fin (r i) ↦ x ⟨i,j⟩)) := by
  let b := Basis.ofVectorSpace ℂ V
  apply (Basis.piTensorProduct (fun i : ι ↦ Basis.piTensorProduct (fun _ : Fin (r i) ↦ b))).ext_elem
  intro p
  unfold group
  dsimp only
  rw [repr_eq]
  simp only [Basis.piTensorProduct_repr_tprod_apply, Fintype.prod_sigma, Equiv.piCurry_symm_apply]
  rfl

theorem flatten_tprod (x : ∀ i, Fin (r i) → V) :
    (group r V).symm (tprod ℂ (fun i ↦ tprod ℂ (x i))) = tprod ℂ (Sigma.uncurry x) := by
  apply (group r V).injective
  rw [LinearEquiv.apply_symm_apply, group_tprod]
  rfl

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Naturality also holds for non-invertible maps, in particular for the inclusions
of the summands into the direct sum. -/
theorem group_map (f : V →ₗ[ℂ] W) (z : Flat r V) :
    group r W (PiTensorProduct.map (fun _ : Slots r ↦ f) z) =
    PiTensorProduct.map (fun i ↦ PiTensorProduct.map (fun _ : Fin (r i) ↦ f)) (group r V z) := by
  suffices h : (group r W).toLinearMap.comp (PiTensorProduct.map (fun _ : Slots r ↦ f)) =
      (PiTensorProduct.map (fun i ↦ PiTensorProduct.map (fun _ : Fin (r i) ↦ f))).comp
        (group r V).toLinearMap from DFunLike.congr_fun h z
  apply PiTensorProduct.ext
  refine MultilinearMap.ext fun x ↦ ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, group_tprod]

theorem flatten_map (f : V →ₗ[ℂ] W) (z : Grouped r V) :
    PiTensorProduct.map (fun _ : Slots r ↦ f) ((group r V).symm z) =
      (group r W).symm (PiTensorProduct.map (fun i ↦ PiTensorProduct.map (fun _ : Fin (r i) ↦ f)) z) := by
  apply (group r W).injective
  rw [group_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- A coordinate nonvanishing on each block gives a nonvanishing coordinate
on the tensor. This also covers the empty product. -/
theorem tprod_ne_zero {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    (x : ∀ i, X i) (hx : ∀ i, x i ≠ 0) : tprod ℂ x ≠ 0 := by
  classical
  let b := fun i ↦ Basis.ofVectorSpace ℂ (X i)
  have : ∀ i, ∃ j, (b i).repr (x i) j ≠ 0 := by
    intro i
    by_contra! he
    exact hx i ((b i).ext_elem fun j ↦ by rw [he, map_zero]; rfl)
  choose p hp using this
  intro h
  have h0 := Basis.piTensorProduct_repr_tprod_apply b x p
  rw [h, map_zero, Finsupp.zero_apply] at h0
  exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hp i) h0.symm

#print axioms group_tprod
#print axioms flatten_tprod
#print axioms flatten_map
#print axioms tprod_ne_zero
end Positive.Active.Deng.TensorBlocks
end
