import DengTensorFlatten
import DengTensorSplit
import DengTensorAlternating

/-! # Simultaneous determinant tensors in the ambient tensor power

The index of each block and its multiplicity are independent. In particular,
several copies of the same Hodge summand may occur. The resulting line is in a
specified weight space; it is not asserted to exhaust that space. -/
noncomputable section
open Module PiTensorProduct
namespace Positive.Active.Deng.TensorBlocks
open TensorAlt
variable {ι κ V W : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {r : ι → ℕ}

/-- The alternating tensors of all blocks in one ordinary tensor power. -/
def multiAlt (v : ∀ i, Fin (r i) → V) : Flat r V :=
  (group r V).symm (tprod ℂ (fun i ↦ altTensor V (r i) (v i)))

theorem map_multiAlt (f : V →ₗ[ℂ] W) (v : ∀ i, Fin (r i) → V) :
    PiTensorProduct.map (fun _ : Slots r ↦ f) (multiAlt v) = multiAlt (fun i ↦ f ∘ v i) := by
  simp only [multiAlt, flatten_map, PiTensorProduct.map_tprod, map_altTensor]

private theorem subspace_nonzero {n : ℕ} {U : Submodule ℂ V} (b : Basis (Fin n) ℂ U) :
    altTensor V n (fun j ↦ (b j : V)) ≠ 0 := by
  let f := (PiTensorProduct.map (fun _ : Fin n ↦ U.subtype)).comp (exteriorToTensor U n)
  have hf : Function.Injective f := map_exteriorToTensor_injective n U.subtype_injective
  have h : f (exteriorPower.ιMulti ℂ n b) = altTensor V n (fun j ↦ (b j : V)) := by
    unfold f
    rw [LinearMap.comp_apply, exteriorToTensor_ιMulti, map_altTensor]
    rfl
  rw [← h]
  intro he
  apply altTensor_basis_ne_zero b
  rw [← exteriorToTensor_ιMulti, hf (he.trans (map_zero f).symm), map_zero]

variable {U : ι → Submodule ℂ V}

theorem multiAlt_ne_zero (b : ∀ i, Basis (Fin (r i)) ℂ (U i)) :
    multiAlt (r := r) (fun i j ↦ (b i j : V)) ≠ 0 := by
  rw [multiAlt, EmbeddingLike.map_ne_zero_iff]
  exact tprod_ne_zero _ fun i ↦ subspace_nonzero (b i)

private theorem subspace_change {n : ℕ} {S : Submodule ℂ V} (b c : Basis (Fin n) ℂ S) :
    altTensor V n (fun j ↦ (c j : V)) = b.det c • altTensor V n (fun j ↦ (b j : V)) := by
  have h := congrArg (PiTensorProduct.map (fun _ : Fin n ↦ S.subtype)) (altTensor_changeBasis b c)
  rw [map_smul, map_altTensor, map_altTensor] at h
  exact h

theorem multiAlt_changeBasis (b c : ∀ i, Basis (Fin (r i)) ℂ (U i)) :
    multiAlt (r := r) (fun i j ↦ (c i j : V)) =
      (∏ i, (b i).det (c i)) • multiAlt (r := r) (fun i j ↦ (b i j : V)) := by
  unfold multiAlt
  have h := funext fun i ↦ subspace_change (b i) (c i)
  rw [h, MultilinearMap.map_smul_univ, map_smul]

def parity {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℂ := (↑(Equiv.Perm.sign σ) : ℤ)

private theorem alt_eq_sum {n : ℕ} (v : Fin n → V) :
    altTensor V n v = ∑ σ : Equiv.Perm (Fin n), parity σ • tprod ℂ (v ∘ σ) := by
  simp only [altTensor, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    Units.smul_def, parity, Int.cast_smul_eq_zsmul, Function.comp_def]

/-- Expanding independently in every block gives pure tensors on the actual slots. -/
theorem multiAlt_eq_sum [DecidableEq ι] (v : ∀ i, Fin (r i) → V) :
    multiAlt v = ∑ σ : ∀ i, Equiv.Perm (Fin (r i)), (∏ i, parity (σ i)) •
      tprod ℂ (Sigma.uncurry (fun i ↦ v i ∘ σ i)) := by
  unfold multiAlt
  simp only [alt_eq_sum]
  rw [MultilinearMap.map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, map_smul, flatten_tprod]

theorem multiAlt_mem (p : κ → ℤ) (A : κ → Submodule ℂ V) (a : ι → κ)
    (v : ∀ i, Fin (r i) → V) (hv : ∀ i j, v i j ∈ A (a i)) :
    multiAlt v ∈ tensorWeightSpace (Slots r) p A (∑ i, (r i : ℤ) * p (a i)) := by
  classical
  rw [multiAlt_eq_sum]
  refine Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ ?_
  refine tprod_mem_tensorWeightSpace (w := fun s : Slots r ↦ a s.1) ?_ ?_
  · simp [Slots, Fintype.sum_sigma]
  · exact fun s ↦ hv s.1 (σ s.1 s.2)

#print axioms multiAlt_changeBasis
#print axioms multiAlt_mem
#print axioms multiAlt_ne_zero
#print axioms map_multiAlt
end Positive.Active.Deng.TensorBlocks
end
