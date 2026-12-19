import PositivePeriodGerm
import PositiveTensorFaithful

open Q478.Hodge
namespace Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {G D E M X I : Type} [Group G] [MulAction G D]
  [AddCommGroup E] [Module ℝ E] [DistribMulAction G E] [SMulCommClass G ℝ E]
  [AddCommGroup M] [Module ℝ M]
  {U : I → Set X} {f : I → X → D} (B : PeriodCoord G E M U f)

def periodIdentity (i : I) : M :=
  (B i).symm ⟨LinearMap.id, fun _ _ _ => rfl⟩

theorem periodIdentity_val (i : I) :
    (B i (periodIdentity B i)).val = (LinearMap.id : E →ₗ[ℝ] E) := by
  unfold periodIdentity
  rw [LinearEquiv.apply_symm_apply]

theorem periodIdentity_ne_zero [Nontrivial E] (i : I) : periodIdentity B i ≠ 0 := by
  intro h
  have he := periodIdentity_val B i
  rw [h,map_zero] at he
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  exact hx (congrArg (fun T : E →ₗ[ℝ] E => T x) he.symm)

theorem periodIdentity_change {i j : I} {g : G} {A : M ≃ₗ[ℝ] M}
    (ha : representsChange B i j g A) :
    A (periodIdentity B i) = periodIdentity B j := by
  apply (B j).injective
  apply Subtype.ext
  rw [ha, periodIdentity_val, periodIdentity_val]
  apply LinearMap.ext
  intro x
  exact smul_inv_smul g x

theorem periodIdentity_germ {R : Type} [TopologicalSpace R] {s t : R → X} {r : R}
    {i j : I} {A : M ≃ₗ[ℝ] M} (ha : periodGerm B i j s t r A) :
    A (periodIdentity B i) = periodIdentity B j := by
  obtain ⟨_,_,h⟩ := ha
  exact periodIdentity_change B h

inductive PeriodChangeChain (B : PeriodCoord G E M U f) : I → I → (M ≃ₗ[ℝ] M) → Prop
  | refl (i : I) : PeriodChangeChain B i i 1
  | step {i j : I} {g : G} {A : M ≃ₗ[ℝ] M} (ha : representsChange B i j g A) :
      PeriodChangeChain B i j A
  | rev {i j : I} {A : M ≃ₗ[ℝ] M} (ha : PeriodChangeChain B i j A) :
      PeriodChangeChain B j i A⁻¹
  | comp {i j k : I} {A C : M ≃ₗ[ℝ] M} (ha : PeriodChangeChain B i j A)
      (hc : PeriodChangeChain B j k C) : PeriodChangeChain B i k (C * A)

theorem periodIdentity_chain {i j : I} {A : M ≃ₗ[ℝ] M} (ha : PeriodChangeChain B i j A) :
    A (periodIdentity B i) = periodIdentity B j := by
  induction ha with
  | refl => rfl
  | step h => exact periodIdentity_change B h
  | rev h ih =>
    rw [← ih]
    exact LinearEquiv.symm_apply_apply _ _
  | comp h k ih ik =>
    rw [LinearEquiv.mul_apply, ih, ik]

def periodLoopGroup (i : I) : Subgroup (M ≃ₗ[ℝ] M) where
  carrier := {A | PeriodChangeChain B i i A}
  one_mem' := .refl i
  mul_mem' := fun ha hb => PeriodChangeChain.comp hb ha
  inv_mem' := fun ha => PeriodChangeChain.rev ha

theorem periodLoop_fixed (i : I) (A : periodLoopGroup B i) :
    A.val (periodIdentity B i) = periodIdentity B i :=
  periodIdentity_chain B A.property

theorem periodLoop_tensor_injective [Nontrivial E] [FiniteDimensional ℝ M]
    (i : I) {n : ℕ} (hn : 0 < n) :
    Function.Injective ((tensorAction n).comp (periodLoopGroup B i).subtype) :=
  tensorAction_injective_on hn (periodIdentity_ne_zero B i) _ (periodLoop_fixed B i)

theorem periodLoop_matrix_injective [Nontrivial E] [FiniteDimensional ℝ M]
    (i : I) {n : ℕ} (hn : 0 < n) :
    Function.Injective (tensorComplexMatrix n (periodLoopGroup B i)) :=
  tensorComplexMatrix_injective hn (periodIdentity_ne_zero B i) _ (periodLoop_fixed B i)

#print axioms periodLoop_matrix_injective
end
end Positive
