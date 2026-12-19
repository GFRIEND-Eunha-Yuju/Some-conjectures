import PMKerGram42
noncomputable section
open Filter Topology Module
open scoped TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Twelve.PolarizedDifferential
namespace Positive.Active.Deng.TensorFlag43
open HodgeAdapter TensorGrading GraphReadScalar GraphReadChart PiTensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

variable {ι V W : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {M : Model V}
local notation "𝕋" => PiTensorProduct ℂ (fun _ : ι ↦ V)

/-- The transported pure tensor is a continuous multilinear map. The abstract
algebraic tensor space itself needs no topology. -/
private def transported (e : 𝕋 ≃ₗ[ℂ] W) : ContinuousMultilinearMap ℂ (fun _ : ι ↦ V) W := by
  classical
  refine ⟨e.toLinearMap.compMultilinearMap (tprod ℂ), ?_⟩
  let b := finBasis ℂ V
  let c := Basis.piTensorProduct (fun _ : ι ↦ b)
  have he (v : ι → V) : e (tprod ℂ v) =
      ∑ j : ι → Fin (finrank ℂ V), (∏ i, b.coord (j i) (v i)) • e (c j) := by
    conv_lhs => rw [← c.sum_repr (tprod ℂ v)]
    simp only [map_sum, map_smul, Basis.coord_apply, c, Basis.piTensorProduct_repr_tprod_apply]
  change Continuous (fun v : ι → V ↦ e (tprod ℂ v))
  simp only [he]
  refine continuous_finsetSum _ fun j _ ↦ Continuous.smul ?_ continuous_const
  exact continuous_finsetProd _ fun i _ ↦
    (b.coord (j i)).toContinuousLinearMap.continuous.comp (continuous_apply i)

private theorem pure_mem (e : 𝕋 ≃ₗ[ℂ] W) {B : Flag M} {p : ℤ} {w : ι → ℤ} {v : ι → V}
    (hw : p ≤ ∑ i, w i) (hv : ∀ i, v i ∈ B.fil (w i)) :
    transported e v ∈ ((total ι B).step p).map e.toLinearMap := by
  refine Submodule.mem_map.mpr ⟨tprod ℂ v, ?_, rfl⟩
  rw [total, tensorHodgeGrading_step, grading_step]
  exact Submodule.subset_span ⟨w,v,hw,hv,rfl⟩

variable [DecidableEq ι]

/-- Lift one generator of the tensor step. In each Leibniz summand only the
differentiated factor costs one filtration level. -/
private theorem pure_lift (e : 𝕋 ≃ₗ[ℂ] W) {F : ℂ → Flag M}
    (h : Horizontal (fun t ↦ (F t).fil) 0) {p : ℤ} {w : ι → ℤ} {v : ι → V}
    (hw : p ≤ ∑ i, w i) (hv : ∀ i, v i ∈ (F 0).fil (w i)) :
    ∃ s, IsSection (fun t q ↦ ((total ι (F t)).step q).map e.toLinearMap) 0 p s ∧
      s 0 = e (tprod ℂ v) ∧ ∀ a, fderiv ℂ s 0 a ∈ ((total ι (F 0)).step (p-1)).map e.toLinearMap := by
  choose σ hσ he hd using fun i ↦ h.lift (w i) (v i) (hv i)
  let f := fun t i ↦ σ i t
  have hf : AnalyticAt ℂ f 0 := AnalyticAt.pi (fun i ↦ (hσ i).hol)
  have hf0 : f 0 = v := funext he
  refine ⟨transported e ∘ f, ⟨(transported e).analyticAt.comp hf, ?_⟩, ?_, ?_⟩
  · filter_upwards [eventually_all.mpr (fun i ↦ (hσ i).mem)] with t ht
    exact pure_mem e hw ht
  · rw [Function.comp_apply, hf0]; rfl
  · intro a
    have hdf := hasFDerivAt_pi.mpr fun i ↦ (hσ i).hol.differentiableAt.hasFDerivAt
    have hds := ((transported e).hasFDerivAt _ |>.comp 0 hdf).fderiv
    rw [hds, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    apply pure_mem e (w := Function.update w i (w i - 1))
    · rw [Finset.sum_update_of_mem (Finset.mem_univ i), sub_add_eq_add_sub,
        Finset.sdiff_singleton_eq_erase, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact sub_le_sub hw le_rfl
    · intro j
      by_cases hj : j = i
      · subst j; rw [Function.update_self, Function.update_self]; exact hd i a
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (hσ j).mem.self_of_nhds

variable [FiniteDimensional ℂ W]

/-- Transport the total tensor filtration to any finite-dimensional normed
realisation. Rank control uses the local tensor chart; the section lifts use
only the original horizontality and the multilinear Leibniz rule. -/
theorem horizontal (e : (PiTensorProduct ℂ (fun _ : ι ↦ V)) ≃ₗ[ℂ] W) {F : ℂ → Flag M}
    (hF : HolAt F 0) (h : Horizontal (fun t ↦ (F t).fil) 0) :
    Horizontal (fun t p ↦ ((total ι (F t)).step p).map e.toLinearMap) 0 := by
  constructor
  · intro p
    filter_upwards [hF.continuousAt.eventually (F 0).hood_mem_nhds] with t ht
    let : FiniteDimensional ℂ 𝕋 := e.symm.finiteDimensional
    have hle : (total ι (F t)).step p ≤
        ((total ι (F 0)).step p).map (tensorForward ι (F 0) (F t)) := by
      intro z hz
      exact Submodule.mem_map.mpr ⟨tensorBack ι (F 0) (F t) z, tensorBack_mem ht hz,
        tensorForward_back ht z⟩
    rw [e.finrank_map_eq, e.finrank_map_eq]
    exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  · intro p z hz
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hz
    clear hz
    rw [total, tensorHodgeGrading_step, grading_step] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w,u,hw,hu,rfl⟩ := hv
      exact pure_lift e h hw hu
    | zero =>
      refine ⟨fun _ ↦ 0, ⟨analyticAt_const, Eventually.of_forall fun _ ↦ zero_mem _⟩,
        (map_zero _).symm, fun a ↦ ?_⟩
      rw [fderiv_fun_const, Pi.zero_apply, zero_apply]
      exact zero_mem _
    | add x y _ _ hx hy =>
      obtain ⟨s,hs,es,ds⟩ := hx
      obtain ⟨u,hu,eu,du⟩ := hy
      refine ⟨fun t ↦ s t + u t, ⟨hs.hol.add hu.hol, ?_⟩, ?_, fun a ↦ ?_⟩
      · filter_upwards [hs.mem,hu.mem] with t hst hut using Submodule.add_mem _ hst hut
      · simp only [es, eu, map_add]
      · rw [fderiv_fun_add hs.hol.differentiableAt hu.hol.differentiableAt,
          add_apply]
        exact Submodule.add_mem _ (ds a) (du a)
    | smul c x _ hx =>
      obtain ⟨s,hs,es,ds⟩ := hx
      refine ⟨fun t ↦ c • s t, ⟨hs.hol.const_smul (c := c), ?_⟩, ?_, fun a ↦ ?_⟩
      · filter_upwards [hs.mem] with t hst using Submodule.smul_mem _ c hst
      · simp only [es, map_smul]
      · rw [fderiv_fun_const_smul hs.hol.differentiableAt c, smul_apply]
        exact Submodule.smul_mem _ c (ds a)
end Positive.Active.Deng.TensorFlag43
end
