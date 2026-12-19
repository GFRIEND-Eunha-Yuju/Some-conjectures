import DengGriffithsPower
import DengTensorProductLine

/-! # The tensor of top exterior powers and its transition maps

Identify the entire image of the canonical exterior-power inclusion, not just
a decomposable element. Give the transport rule in ambient coordinates, so it
also applies to graph frames whose central flags have different markings. -/
noncomputable section
open Module PiTensorProduct
namespace Positive.Active.Deng
namespace TensorBlocks
open TensorAlt
variable {ι V W : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {r : ι → ℕ} {U : ι → Submodule ℂ V}

theorem range_detInclusion (b : ∀ i, Basis (Fin (r i)) ℂ (U i)) :
    LinearMap.range (detInclusion r U) = ℂ ∙ multiAlt (r := r) (fun i j ↦ (b i j : V)) := by
  have hr := finrank_range_detInclusion b
  let := FiniteDimensional.of_finrank_pos (hr.symm ▸ Nat.one_pos : 0 < finrank ℂ (LinearMap.range (detInclusion r U)))
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨_, detInclusion_tprod_basis b⟩
  · exact (finrank_span_singleton (multiAlt_ne_zero b)).trans hr.symm

/-- No independence or full-rank condition on the columns is needed. -/
theorem altTensor_columns {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → W) :
    altTensor W n (fun j ↦ ∑ i, D i j • y i) = D.det • altTensor W n y := by
  let e := Pi.basisFun ℂ (Fin n)
  let f := e.constr ℂ y
  let x : Fin n → (Fin n → ℂ) := fun j i ↦ D i j
  have hi (j : Fin n) : f (x j) = ∑ i, D i j • y i := by
    conv_lhs => rw [← e.sum_repr (x j)]
    simp only [f, map_sum, map_smul, Basis.constr_basis]
    rfl
  have hm : e.toMatrix x = D := by ext i j; rfl
  have hy : f ∘ e = y := funext (fun i ↦ e.constr_basis ℂ y i)
  have h := congrArg (PiTensorProduct.map (fun _ : Fin n ↦ f)) (altTensor_eq_det_smul e x)
  rw [map_smul, map_altTensor, map_altTensor, hy, Basis.det_apply, hm, show f ∘ x = _ from funext hi] at h
  exact h

/-- Simultaneous ambient transport by a linear map and a family of coefficient matrices. -/
theorem multiAlt_transport (f : V →ₗ[ℂ] W) (x : ∀ i, Fin (r i) → V) (y : ∀ i, Fin (r i) → W)
    (D : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) (h : ∀ i j, ∑ k, D i k j • y i k = f (x i j)) :
    PiTensorProduct.map (fun _ : Slots r ↦ f) (multiAlt x) = (∏ i, (D i).det) • multiAlt y := by
  have he : ∀ i, altTensor W (r i) (f ∘ x i) = (D i).det • altTensor W (r i) (y i) := by
    intro i
    rw [← altTensor_columns, show (fun j ↦ ∑ k, D i k j • y i k) = f ∘ x i from funext (h i)]
  rw [map_multiAlt]
  unfold multiAlt
  rw [funext he, MultilinearMap.map_smul_univ, map_smul]
end TensorBlocks

namespace GriffithsPower
open TensorBlocks TensorGrading
variable {κ V : Type*} [Fintype κ] [AddCommGroup V] [Module ℂ V]
  (N : ℕ) (p r : κ → ℕ) (A : ℤ → Submodule ℂ V)

abbrev terms (c : Copies N p) := A (p c.1)

/-- The source has `N * p i` genuine copies of the determinant of the i-th piece. -/
abbrev source := PiTensorProduct ℂ (fun c : Copies N p ↦ ↥(⋀[ℂ]^(r c.1) ↥(A (p c.1))))

def inclusion : source N p r A →ₗ[ℂ] Flat (sizeAt N p r) V :=
  detInclusion (sizeAt N p r) (terms N p A)

theorem inclusion_injective : Function.Injective (inclusion N p r A) := detInclusion_injective _ _

variable {p r A}
theorem range_inclusion (b : Frame p r A) : LinearMap.range (inclusion N p r A) = line N b :=
  range_detInclusion (r := sizeAt N p r) (U := terms N p A) (fun c ↦ b c.1)

/-- The canonical inclusion into the specified graded piece, not the whole tensor power. -/
def gradedInclusion (b : Frame p r A) : source N p r A →ₗ[ℂ] grade (Factors N p r) A (index N p r) :=
  (inclusion N p r A).codRestrict _ fun x ↦ line_le N b (by rw [← range_inclusion N b]; exact ⟨x,rfl⟩)

theorem gradedInclusion_injective (b : Frame p r A) : Function.Injective (gradedInclusion N b) :=
  fun _ _ he ↦ inclusion_injective N p r A (congrArg Subtype.val he)

theorem gradedInclusion_rank (b : Frame p r A) : finrank ℂ (LinearMap.range (gradedInclusion N b)) = 1 := by
  rw [LinearMap.finrank_range_of_inj (gradedInclusion_injective N b),
    ← LinearMap.finrank_range_of_inj (inclusion_injective N p r A), range_inclusion N b, line_rank]

#print axioms gradedInclusion_injective
#print axioms gradedInclusion_rank
#print axioms range_inclusion
#print axioms multiAlt_transport
end GriffithsPower
end Positive.Active.Deng
end
