import DengTensorHodgeSplit
import DengTensorLowering
import PolarizedDifferential

/-! # Griffiths transversality for the tensor Higgs field

The upper steps of the total grading are the convolution of the factor filtrations.
Contractions act on the actual tensor product, not just on its homogeneous pieces.
We use the adjacent derivatives of the polarized flags in a frame and transport
those derivatives at the centre; no derivative of the change of frame is taken.
-/

noncomputable section
set_option autoImplicit false
open Q478.Hodge

namespace Positive.Active.Deng.TensorGrading

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  (ι : Type*) [Fintype ι] (D : HodgeGrading ℂ E)

/-- The split tensor filtration is the usual convolution, including the empty product. -/
theorem tensorHodgeGrading_step (p : ℤ) :
    (tensorHodgeGrading ι D).step p = Submodule.span ℂ
      {z | ∃ (w : ι → ℤ) (x : ι → E), p ≤ ∑ i, w i ∧ (∀ i, x i ∈ D.step (w i)) ∧
        PiTensorProduct.tprod ℂ x = z} := by
  classical
  apply le_antisymm
  · refine iSup₂_le fun k hk ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨w, x, rfl, hx, rfl⟩
    exact Submodule.subset_span ⟨w, x, hk, fun i ↦ D.piece_le_step le_rfl (hx i), rfl⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, x, hw, hx, rfl⟩
  have h (i : ι) : x i ∈ ⨆ k : {k : ℤ // w i ≤ k}, D.piece k.val := by
    rw [iSup_subtype]
    exact hx i
  choose f hf he using fun i ↦ (Submodule.mem_iSup_iff_exists_finsupp _ _).mp (h i)
  have ex : x = fun i ↦ ∑ k ∈ (f i).support, f i k := funext fun i ↦ (he i).symm
  rw [ex, MultilinearMap.map_sum_finset]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  have ha := hw.trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (a i).property))
  exact (tensorHodgeGrading ι D).piece_le_step ha
    (tprod_mem_tensorWeightSpace (p := id) (w := fun i ↦ (a i).val) rfl (fun i ↦ hf i (a i)))

private theorem map_step_of_degree {A : Module.End ℂ E} {n : ℤ}
    (h : ∀ k, ∀ x ∈ D.piece k, A x ∈ D.piece (k - n)) (p : ℤ) :
    (D.step p).map A ≤ D.step (p - n) := by
  refine Submodule.map_le_iff_le_comap.mpr (iSup₂_le fun k hk x hx ↦ ?_)
  exact D.piece_le_step (sub_le_sub_right hk n) (h k x hx)

variable [DecidableEq ι] {θ : Module.End ℂ E}

/-- Fibrewise Griffiths transversality for the sum over all tensor slots. -/
theorem tensorHiggs_map_step_le (hθ : ∀ k, ∀ x ∈ D.piece k, θ x ∈ D.piece (k - 1)) (p : ℤ) :
    ((tensorHodgeGrading ι D).step p).map (tensorHiggs ι θ) ≤
      (tensorHodgeGrading ι D).step (p - 1) :=
  map_step_of_degree _ (fun _ _ hx ↦ tensorHiggs_mem_grade hθ hx) p

/-- The bound for iterates in a single direction. -/
theorem tensorHiggs_pow_map_step_le (hθ : ∀ k, ∀ x ∈ D.piece k, θ x ∈ D.piece (k - 1))
    (n : ℕ) (p : ℤ) :
    ((tensorHodgeGrading ι D).step p).map (tensorHiggs ι θ ^ n) ≤
      (tensorHodgeGrading ι D).step (p - n) :=
  map_step_of_degree _ (fun _ _ hx ↦ tensorHiggs_pow_mem_grade hθ hx n) p

/-- The same bound for ordered products of possibly noncommuting contractions. -/
theorem tensorHiggs_prod_map_step_le (l : List (Module.End ℂ E))
    (hl : ∀ θ ∈ l, ∀ k, ∀ x ∈ D.piece k, θ x ∈ D.piece (k - 1)) (p : ℤ) :
    ((tensorHodgeGrading ι D).step p).map (l.map (tensorHiggs ι)).prod ≤
      (tensorHodgeGrading ι D).step (p - l.length) :=
  map_step_of_degree _ (fun _ _ hx ↦ tensorHiggs_prod_mem_grade l hl hx) p

variable {T : Type*} [AddCommMonoid T] [Module ℂ T]
  (η : T →ₗ[ℂ] Module.End ℂ E) (hη : ∀ u k, ∀ x ∈ D.piece k, η u x ∈ D.piece (k - 1))

/-- The direction-linear tensor field with values in the Hom filtration. -/
def filteredHiggsField : T →ₗ[ℂ] HodgeGrading.endStep (tensorHodgeGrading ι D).step (-1) :=
  LinearMap.codRestrict _ ((tensorHiggs ι).comp η) fun u p _ hx ↦
    tensorHiggs_map_step_le ι D (hη u) p (Submodule.mem_map_of_mem hx)

/-- On homogeneous arguments the filtered field recovers the existing graded arrow. -/
theorem filteredHiggsField_on_grade (p : ℤ) (u : T) (x : grade ι D.piece p) :
    (filteredHiggsField ι D η hη u).val x = (gradedHiggsField ι η hη p u x).val := rfl

end Positive.Active.Deng.TensorGrading

open Q478.Twelve.PeriodFrames Q478.Twelve.PolarizedDifferential
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive.TransportAdapter Positive.Active.Deng Positive.Active.Deng.TensorGrading
open Positive.PathGeneration Positive.PathGeneration.FlagIsometry
open scoped TensorProduct

namespace Positive.Active.PureFrameTate
attribute [local instance] discreteGL discreteGL_spec

variable {W V N G : Type} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup N] [Module ℝ N] [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
  {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {X A I : Type} [TopologicalSpace X] [TopologicalSpace A]
  {M : Model V} [MulAction G (Flag M)] {U : I → Set X} {q : I → X → Flag M}
  {s t : A → X} {e : X → A} {m : Composition s t}
  (C : FrameCover G W N U q s t e m) (H : PureFrameGrading.Compatible b G U q)
  (z : C.Z.TotalSpace) (ι : Type*) [Fintype ι] [DecidableEq ι]

local notation "D₀" => effective C H z
local notation "Dₜ" => tensorHodgeGrading ι D₀

/-- Nilpotence on the entire effective tensor space. This uses homogeneous pieces:
negative filtration steps themselves need not vanish. -/
theorem effective_tensorHiggs_prod_eq_zero (l : List (Module.End ℂ (ℂ ⊗[ℝ] N)))
    (hl : ∀ θ ∈ l, ∀ k, ∀ x ∈ (D₀).piece k, θ x ∈ (D₀).piece (k - 1))
    (hn : (Fintype.card ι : ℤ) * (2 * width M) < l.length) :
    (l.map (tensorHiggs ι)).prod = 0 := by
  apply (Dₜ).ext_on_pieces
  intro k x hx
  rw [LinearMap.zero_apply]
  by_cases hk : (Dₜ).piece k = ⊥
  · rw [hk, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  have hneg := sub_lt_zero.mpr (lt_of_le_of_lt (effective_tensor_bounds C H z ι hk).2 hn)
  have hb : (Dₜ).piece (k - l.length) = ⊥ := effective_tensor_eq_bot C H z ι (.inl hneg)
  have hx' : (l.map (tensorHiggs ι)).prod x ∈ (Dₜ).piece (k - l.length) :=
    tensorHiggs_prod_mem_grade l hl hx
  rwa [hb, Submodule.mem_bot] at hx'

variable (i : I) (o : U i) {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
  (c : T → X) (x : T)

/-- The actual adjacent graded derivatives read through the frame at `c x`. -/
def frameLowering : T →ₗ[ℂ] Module.End ℂ (ℂ ⊗[ℝ] N) :=
  (identify i C b z).conj.toLinearMap.comp (lowering (flagsAt H i o ∘ c) x)

local notation "η" => frameLowering C H z i o c x

/-- On an identified Hodge block this is precisely the polarized `theta`. -/
theorem frameLowering_on_grade (u : T) {k : ℤ} {v : chartSpace G b U q i}
    (hv : v ∈ (flagsAt H i o (c x)).grade k) :
    η u (identify i C b z v) = identify i C b z (theta (flagsAt H i o ∘ c) x k u ⟨v, hv⟩).val := by
  change (identify i C b z).conj (lowering (flagsAt H i o ∘ c) x u) _ = _
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
    lowering_on_grade (F := flagsAt H i o ∘ c) (x := x) u (p := k) hv]

/-- For horizontal flags the graded input of an analytic section is sent to the
next component of its actual derivative, in the fixed frame at the centre. -/
theorem frameLowering_section (h : Horizontal (fun y ↦ (flagsAt H i o (c y)).fil) x)
    {p : ℤ} {σ : T → chartSpace G b U q i}
    (hσ : IsSection (fun y ↦ (flagsAt H i o (c y)).fil) x p σ) (u : T) :
    η u (identify i C b z ((flagsAt H i o (c x)).Q p (σ x))) =
      identify i C b z ((flagsAt H i o (c x)).Q (p - 1) (fderiv ℂ σ x u)) := by
  change (identify i C b z).conj (lowering (flagsAt H i o ∘ c) x u) _ = _
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact congrArg (identify i C b z) (lowering_section (F := flagsAt H i o ∘ c) h hσ u)

variable (hc : c x ∈ U i) (hz : C.Z.proj z = c x)
include hc hz

/-- No lowering hypothesis on the effective fibre: it follows from `at_frame`. -/
theorem frameLowering_degree (u : T) (k : ℤ) (w : ℂ ⊗[ℝ] N) (hw : w ∈ (D₀).piece k) :
    η u w ∈ (D₀).piece (k - 1) := by
  have hg := (at_frame C H i o (c x) hc z hz).2.1
  obtain ⟨v, rfl⟩ := (identify i C b z).surjective w
  rw [frameLowering_on_grade C H z i o c x u ((hg k v).mpr hw)]
  exact (hg (k - 1) _).mp (Subtype.property _)

/-- The tensor field as a linear function of the tangent direction. -/
def frameTensorHiggs : T →ₗ[ℂ] Module.End ℂ (PiTensorProduct ℂ (fun _ : ι ↦ ℂ ⊗[ℝ] N)) :=
  (tensorHiggs ι).comp η

local notation "Θ" => frameTensorHiggs C H z ι i o c x

/-- Griffiths transversality in the project's Hom filtration, for the actual chart. -/
theorem frameTensorHiggs_mem_endStep (u : T) :
    Θ u ∈ HodgeGrading.endStep (Dₜ).step (-1) :=
  (filteredHiggsField ι D₀ η (frameLowering_degree C H z i o c x hc hz) u).property

/-- One-step transversality, directly as an inclusion of submodules. -/
theorem frameTensorHiggs_map_step_le (u : T) (p : ℤ) :
    ((Dₜ).step p).map (Θ u) ≤ (Dₜ).step (p - 1) :=
  tensorHiggs_map_step_le ι D₀ (frameLowering_degree C H z i o c x hc hz u) p

/-- Iterating a fixed contraction shifts the tensor filtration by at most `n`. -/
theorem frameTensorHiggs_pow_map_step_le (u : T) (n : ℕ) (p : ℤ) :
    ((Dₜ).step p).map (Θ u ^ n) ≤ (Dₜ).step (p - n) :=
  tensorHiggs_pow_map_step_le ι D₀ (frameLowering_degree C H z i o c x hc hz u) n p

private theorem list_degree (l : List T) :
    ∀ θ ∈ l.map η, ∀ k, ∀ w ∈ (D₀).piece k, θ w ∈ (D₀).piece (k - 1) := by
  intro θ hθ
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hθ
  exact frameLowering_degree C H z i o c x hc hz u

/-- Iteration along any ordered list of tangent directions. -/
theorem frameTensorHiggs_prod_map_step_le (l : List T) (p : ℤ) :
    ((Dₜ).step p).map (l.map Θ).prod ≤ (Dₜ).step (p - l.length) := by
  simpa only [frameTensorHiggs, LinearMap.coe_comp, List.map_map, List.length_map] using
    tensorHiggs_prod_map_step_le ι D₀ (l.map η) (list_degree C H z i o c x hc hz l) p

/-- All mixed contractions past the effective upper weight vanish identically. -/
theorem frameTensorHiggs_prod_eq_zero (l : List T)
    (hn : (Fintype.card ι : ℤ) * (2 * width M) < l.length) : (l.map Θ).prod = 0 := by
  simpa only [frameTensorHiggs, LinearMap.coe_comp, List.map_map] using
    effective_tensorHiggs_prod_eq_zero C H z ι (l.map η)
      (list_degree C H z i o c x hc hz l) (by rwa [List.length_map])

/-- Single-direction nilpotence on the full tensor space. -/
theorem frameTensorHiggs_pow_eq_zero (u : T) {n : ℕ}
    (hn : (Fintype.card ι : ℤ) * (2 * width M) < n) : Θ u ^ n = 0 := by
  simpa only [List.map_replicate, List.prod_replicate] using
    frameTensorHiggs_prod_eq_zero C H z ι i o c x hc hz (List.replicate n u)
      (by rwa [List.length_replicate])

omit hc hz in
/-- On a tensor of graded section values, the field is the sum of their projected
section derivatives, one slot at a time. Only the centre is identified with the fibre. -/
theorem frameTensorHiggs_sections (h : Horizontal (fun y ↦ (flagsAt H i o (c y)).fil) x)
    (w : ι → ℤ) (σ : ι → T → chartSpace G b U q i)
    (hσ : ∀ j, IsSection (fun y ↦ (flagsAt H i o (c y)).fil) x (w j) (σ j)) (u : T) :
    let v := fun j ↦ identify i C b z ((flagsAt H i o (c x)).Q (w j) (σ j x))
    Θ u (PiTensorProduct.tprod ℂ v) = ∑ j, PiTensorProduct.tprod ℂ
      (Function.update v j (identify i C b z
        ((flagsAt H i o (c x)).Q (w j - 1) (fderiv ℂ (σ j) x u)))) := by
  intro v
  change tensorHiggs ι (η u) (PiTensorProduct.tprod ℂ v) = _
  rw [tensorHiggs_tprod]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show η u (v j) = _ from frameLowering_section C H z i o c x h (hσ j) u]

end Positive.Active.PureFrameTate
end
