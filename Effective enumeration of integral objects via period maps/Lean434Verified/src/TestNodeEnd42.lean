import IsolatedNodeReduction
import PolarizedDifferential

/-!
§6 → §§4.1–4.2.  Work with the actual prescribed group and *any* family of
representatives on the modification.  The isolated-fibre test is restricted
to the isomorphism open.  The §4 rank statements refer to the chosen branch,
not a possibly different representative witnessing `FullAt`.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Topology TopologicalSpace Filter Set
open scoped Manifold ContDiff TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Res Q478.Res.Glue Positive.PathGeneration Positive.Resolved
open Positive.PeriodDifferential Positive.HodgeAdapter
open Q478.Twelve.PolarizedDifferential Q478.Twelve.CentralPolarization
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.TheoremSix.Isolated.NodeEnd
open FlagIsometry Positive.Active.PeriodDomainInput Q478.Hodge.HodgeGrading NodeCharts
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

section Charts
variable {X : Type} [TopologicalSpace X] [Plots X] {U T : Set X}
    {M : Model V} {q : X → Flag M}

private theorem dense_in_chart (ho : IsOpen U) (hd : Dense T) {n : ℕ}
    (c : Analytic.Chart X (Cn n)) :
    c.target ∩ c.symm ⁻¹' U ⊆ closure (c.target ∩ c.symm ⁻¹' (U ∩ T)) := by
  intro z hz
  have h := (c.open_source.inter ho).inter_closure ⟨⟨c.map_target hz.1,hz.2⟩,hd (c.symm z)⟩
  have e := mem_closure_image (c.continuousAt (c.map_target hz.1)) h
  rw [c.right_inv hz.1] at e
  refine closure_mono ?_ e
  rintro _ ⟨x,⟨⟨hx,hu⟩,ht⟩,rfl⟩
  exact ⟨c.map_source hx,show c.symm (c x) ∈ U ∩ T by rw [c.left_inv hx]; exact ⟨hu,ht⟩⟩

/-- Even at an exceptional centre, openness is a local differential test;
only the density argument uses the restriction to `T`. -/
private theorem extend_immersion (ho : IsOpen U) (hd : Dense T)
    (hh : ChartHorizontal U q) (hi : ChartImmersion (U ∩ T) q) : ChartImmersion U q := by
  intro n c
  let s := c.target ∩ c.symm ⁻¹' U
  let F := q ∘ c.symm
  have os : IsOpen s := c.continuousOn_symm.isOpen_inter_preimage c.open_target ho
  have hor (x) (hx : x ∈ s) : Horizontal (fun w ↦ (F w).fil) x := hh c x hx.1 hx.2
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    rintro a ⟨ha,hk⟩
    have he := (Horizontal.continuousAt (F := F) (hor a ha)).eventually (F a).hood_mem_nhds
    obtain ⟨t,sub,ot,at'⟩ := mem_nhds_iff.mp ((os.eventually_mem ha).and he)
    let g := fun w ↦ (F a).chart (F w)
    have an (x) (hx : x ∈ t) : AnalyticAt ℂ g x :=
      (hor x (sub hx).1).analyticAt_chart (sub hx).2
    have iffRank (x) (hx : x ∈ t) : diffRank g x = Module.finrank ℂ (Cn n) ↔
        invisible (fun y ↦ (F y).fil) x = ⊥ := by
      rw [← chart_ker (hor x (sub hx).1) (sub hx).2,LinearMap.ker_eq_bot,full_rank_iff]
      rfl
    have opRank := isOpen_full_rank ot (fun x hx ↦ (an x hx).contDiffAt)
    filter_upwards [opRank.mem_nhds ⟨at',(iffRank a at').mpr hk⟩] with x hx
    exact ⟨(sub hx.1).1,(iffRank x hx.1).mp hx.2⟩
  · refine (dense_in_chart ho hd c).trans (closure_minimal ?_ isClosed_closure)
    exact (hi c).2.trans (closure_mono fun x hx ↦ ⟨⟨hx.1.1,hx.1.2.1⟩,hx.2⟩)
end Charts

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X}
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {period : J.obj.ratPt → Set (D.Domain b)}

/-- Applicable in particular to the representatives already chosen by the
whole-node construction. No new local lifts need to be chosen. -/
theorem branch_charts {f : I.obj ⟶ J.obj} [IsFinite f.hom]
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    (A : Part I J f hp) (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (H : ∀ x, Representative D b Γ hΓ (period ∘ A.toAtlas) x) (i) (g : Γ) :
    ChartHorizontal (patch H i) (branch H i g) ∧
    ChartImmersion (patch H i) (branch H i g) ∧
    ChartImmersion (patch H i ∩ A.W) (branch H i g) := by
  let := D.flagAction b Γ hΓ
  obtain ⟨ow,dw,df⟩ := A.fibres hf
  have hh : ChartHorizontal (patch H i) (branch H i g) := by
    intro n c z hz hu
    obtain ⟨_,d,hm,hor⟩ := NodeCharts.horizontal H i g (c.symm z) hu
    have h := c.symm_regAt hz
    apply (hor.comp (φ := d ∘ c.symm) (z := z) ((d.regAt hm).comp h).analyticAt).congr
    filter_upwards [h.continuousAt.eventually (d.eventually_left_inv hm)] with w hw
    exact congrArg (fun y ↦ (branch H i g y).fil) hw
  have ho := NodeCharts.op H i
  have hw : ChartHorizontal (patch H i ∩ A.W) (branch H i g) :=
    fun c z hz hu ↦ hh c z hz hu.1
  have hi : ChartImmersion (patch H i ∩ A.W) (branch H i g) := by
    apply hw.immersion (ho.inter ow)
    intro x hx
    have iso := isolated_of_discrete_lift (q := period ∘ A.toAtlas) ow (fun d ↦ (df d).2) hx.2
    filter_upwards [ho.eventually_mem hx.1,iso] with y hy hi eq
    apply hi
    apply Subtype.val_injective.image_injective
    rw [← NodeCharts.orbit H i g y hy,← NodeCharts.orbit H i g x hx.1,eq]
  exact ⟨hh,extend_immersion ho dw hh hi,hi⟩

/-- A single fixed resolution works for every finite reduced node, hence for
closed nodes. In each chart the same open dense subset, lying over `A.W`,
works for the chosen lift and all its germ stabilizers at once. -/
theorem of_fixed [IsAffine R.U]
    (hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over))
    (I : ComplexAtlas B) [AlgebraicGeometry.IsReduced I.obj.X]
    (f : I.obj ⟶ J.obj) [IsFinite f.hom] :
    ∃ (S : Split I) (A : Part S.complex J (S.inc ≫ f) hp)
      (H : ∀ x, Representative D b Γ hΓ (period ∘ A.toAtlas) x),
      IsOpen A.W ∧ Dense A.W ∧ ∀ i (g : Γ),
        let U := patch H i
        let q := branch H i g
        ChartHorizontal U q ∧ ChartImmersion U q ∧ ChartImmersion (U ∩ A.W) q ∧
        ∀ {n : ℕ} (c : Analytic.Chart (A.N.π.An (Sp.pt (.id ℂ))) (Cn n)),
          let F := q ∘ c.symm
          let G := {z | z ∈ c.target ∩ c.symm ⁻¹' (U ∩ A.W) ∧ Function.Injective (lowering F z)}
          IsOpen G ∧ c.target ∩ c.symm ⁻¹' U ⊆ closure G ∧
          ∀ z ∈ G, ∃ h : Horizontal (fun w ↦ (F w).fil) z,
            ∀ {K : Set (Module.End ℂ V)} (hK : K ⊆ germFixing (D.model b) (fun w ↦ (F w).fil) z),
              Function.Injective (centralLowering h hK) ∧ Function.Injective (centralArrow h hK 0) := by
  obtain ⟨S⟩ := split_exists I
  have : IsFinite (S.inc ≫ f).hom := inferInstanceAs (IsFinite (S.e.hom ≫ f.hom))
  obtain ⟨A,_⟩ := S.modify hp f dim
  let H := fun x ↦ Classical.choice (NodeCharts.representative (obs := period ∘ A.toAtlas)
    (hΓ := hΓ) (A.pure hl).flags x)
  obtain ⟨ow,dw,_⟩ := A.fibres hf
  refine ⟨S,A,H,ow,dw,?_⟩
  intro i g
  obtain ⟨hh,hi,hw⟩ := branch_charts A hf H i g
  refine ⟨hh,hi,hw,?_⟩
  intro n c
  have hh' : ChartHorizontal (patch H i ∩ A.W) (branch H i g) :=
    fun c z hz hu ↦ hh c z hz hu.1
  obtain ⟨og,dg,hg⟩ := chart_central_lowering hh' hw c
  refine ⟨og,(dense_in_chart (NodeCharts.op H i) dw c).trans (closure_minimal dg isClosed_closure),?_⟩
  intro z hz
  refine ⟨hh' c z hz.1.1 hz.1.2,?_⟩
  intro K hK
  exact ⟨(hg z hz hK).1,(hg z hz hK).2.1⟩

#print axioms branch_charts
#print axioms of_fixed
end Positive.TheoremSix.Isolated.NodeEnd
end
