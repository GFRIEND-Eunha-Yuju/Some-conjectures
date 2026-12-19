import Mathlib.Algebra.DirectSum.Module
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! # Total Hodge weights on the tensor power

The generators use arbitrary homogeneous vectors. A basis of each summand is used
only in the proof, to identify these spans with disjoint parts of the tensor basis.
-/

noncomputable section
open Module
namespace Positive.Active.Deng

variable {κ V : Type*} [AddCommGroup V] [Module ℂ V]
variable (ι : Type*) [Fintype ι] (p : κ → ℤ) (U : κ → Submodule ℂ V)

/-- The span of pure tensors of total weight `k`, allowing repeated weights in `p`. -/
def tensorWeightSpace (k : ℤ) : Submodule ℂ (PiTensorProduct ℂ (fun _ : ι ↦ V)) :=
  Submodule.span ℂ {z | ∃ (w : ι → κ) (v : ι → V),
    (∑ i, p (w i)) = k ∧ (∀ i, v i ∈ U (w i)) ∧ PiTensorProduct.tprod ℂ v = z}

variable {ι p U} in
/-- A homogeneous pure tensor belongs to its total weight space. -/
theorem tprod_mem_tensorWeightSpace {w : ι → κ} {v : ι → V} {k : ℤ}
    (hw : ∑ i, p (w i) = k) (hv : ∀ i, v i ∈ U (w i)) :
    PiTensorProduct.tprod ℂ v ∈ tensorWeightSpace ι p U k :=
  Submodule.subset_span ⟨w, v, hw, hv, rfl⟩

/-- Grouping a basis by an integer label gives an internal direct sum. -/
private theorem isInternal_weightFibres {α : Type*} (b : Basis α ℂ V) (f : α → ℤ) :
    DirectSum.IsInternal (fun k ↦ Submodule.span ℂ (b '' {a | f a = k})) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · refine iSupIndep_def.mpr fun k ↦ ?_
    refine (b.linearIndependent.disjoint_span_image (s := {a | f a = k})
      (t := {a | f a ≠ k}) (Set.disjoint_left.mpr fun _ h hn ↦ hn h)).mono_right ?_
    exact iSup₂_le fun j hj ↦ Submodule.span_mono (Set.image_mono fun a ha he ↦
      hj ((Eq.symm ha).trans he))
  · rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact Submodule.mem_iSup_of_mem (f a) (Submodule.subset_span ⟨a, rfl, rfl⟩)

variable [DecidableEq κ]

/-- In any collected basis, the weight space is exactly the span of the tensor basis
vectors of the prescribed weight. A nonzero coordinate must match every factor label. -/
theorem tensorWeightSpace_eq_span (hU : DirectSum.IsInternal U)
    {α : κ → Type*} (b : ∀ a, Basis (α a) ℂ (U a)) (k : ℤ) :
    tensorWeightSpace ι p U k =
      Submodule.span ℂ (Basis.piTensorProduct (fun _ : ι ↦ hU.collectedBasis b) ''
        {a | ∑ i, p (a i).1 = k}) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, v, rfl, hv, rfl⟩
    apply (Basis.mem_span_image _).mpr
    intro a ha
    have hn := Finsupp.mem_support_iff.mp ha
    rw [Basis.piTensorProduct_repr_tprod_apply] at hn
    refine Finset.sum_congr rfl fun i hi ↦ congrArg p ?_
    by_contra h
    exact hn (Finset.prod_eq_zero hi (hU.collectedBasis_repr_of_mem_ne b (Ne.symm h) (hv i)))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [Basis.piTensorProduct_apply]
    exact tprod_mem_tensorWeightSpace (w := fun i ↦ (a i).1) ha
      (fun i ↦ hU.collectedBasis_mem b (a i))

/-- Total Hodge weights split the tensor power, with no finiteness assumption on the
summands or their label set. The tensor index type may be empty. -/
theorem tensorWeightSpace_isInternal (hU : DirectSum.IsInternal U) :
    DirectSum.IsInternal (tensorWeightSpace ι p U) := by
  rw [funext (tensorWeightSpace_eq_span ι p U hU (fun a ↦ Basis.ofVectorSpace ℂ (U a)))]
  exact isInternal_weightFibres _ _

end Positive.Active.Deng
