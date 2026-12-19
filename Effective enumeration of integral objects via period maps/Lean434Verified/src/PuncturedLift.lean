import ResolvedBoundary

/-! # Lifting the actual transverse arc into the interior of the compactification

The germ of the transverse parameter is the identity. Thus the arc leaves
its boundary divisor on a punctured disc. The open embedding identifies
this disc with a unique continuous germ in the finite étale cover.
-/
open AlgebraicGeometry CategoryTheory Filter Topology Metric
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData
namespace Positive.OrderComparison.Arc
open TransverseOrders
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

variable {A Z Y : SchFT ℂ} {μ : Z ⟶ Y} {E : Set Y.X} (a : Arc μ E)

/-- The outgoing germ avoids *all* components of the boundary. -/
theorem avoids (hs : IsClosed (μ.hom ⁻¹' E)) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), μ.hom (a.p z).support ∉ E := by
  let I := boundaryIdeal (μ.hom ⁻¹' E)
  have ht : a.t (a.p 0).support ∈ I.stalk (a.p 0).support := by
    rw [show I = _ from rfl, a.upstairs]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hcont : ContinuousAt (fun z => (a.p z).support) 0 :=
    Scheme.pt.continuous_support.continuousAt.comp a.hol.continuousAt
  have hev := hcont.tendsto.eventually (I.eventually_mem_stalk a.regular ht)
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds,
    a.param.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz he hn hE
  have hunit := ((a.p z).eval_ne_zero_iff a.t).mp (he.symm ▸ (show id z ≠ 0 from hn))
  exact (mem_support_iff_stalk_ne_top I).mp ((mem_support_boundaryIdeal hs).mpr hE)
    (Ideal.eq_top_of_isUnit_mem _ hz hunit)

/-- Only equality of the complements of the open images is needed. -/
theorem punctured_lift (w : A ⟶ Z) [IsOpenImmersion w.hom]
    (he : μ.hom ⁻¹' E = (Set.range w.hom)ᶜ) :
    ∃ (r : ℝ) (l : ℂ → A.ratPt), 0 < r ∧ ContinuousOn l (punctured r) ∧
      ∀ z ∈ punctured r, (w.pt (l z)).val = a.p z := by
  classical
  have hs : IsClosed (μ.hom ⁻¹' E) := by rw [he]; exact w.hom.isOpenEmbedding.isOpen_range.isClosed_compl
  let g : A.ratPt → Z.X.pt ℂ := fun x => (w.pt x).val
  have h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt a.p z ∧ a.p z ∈ Set.range g := by
    filter_upwards [a.avoids hs, a.basePoint.filter_mono nhdsWithin_le_nhds,
      a.hol.eventually.filter_mono nhdsWithin_le_nhds] with z hz hb hp
    have hy : (a.p z).support ∈ Set.range w.hom := by
      change (a.p z).support ∉ μ.hom ⁻¹' E at hz
      rw [he, Set.mem_compl_iff, not_not] at hz
      exact hz
    obtain ⟨x,hx⟩ := (w.mem_range_analytic_pt (⟨a.p z,hb⟩ : Z.ratPt)).mpr hy
    exact ⟨hp.continuousAt,x,congrArg Subtype.val hx⟩
  obtain ⟨r,hr,hf⟩ := Metric.mem_nhdsWithin_iff.mp h
  have hp (z) (hz : z ∈ punctured r) : ContinuousAt a.p z ∧ a.p z ∈ Set.range g :=
    hf ⟨by simpa only [Metric.mem_ball,dist_zero_right] using hz.2, hz.1⟩
  obtain ⟨z,_,x,_⟩ := h.exists
  let : Nonempty A.ratPt := ⟨x⟩
  let l := Function.invFun g ∘ a.p
  have hl : Set.EqOn (g ∘ l) a.p (punctured r) :=
    fun z hz => Function.invFun_eq (hp z hz).2
  have hi : IsInducing g := IsInducing.subtypeVal.comp (w.isOpenEmbedding_pt _).isInducing
  refine ⟨r,l,hr,hi.continuousOn_iff.mpr ?_,hl⟩
  exact (show ContinuousOn a.p (punctured r) from
    fun z hz => (hp z hz).1.continuousWithinAt).congr hl

#print axioms avoids
#print axioms punctured_lift
end
end Positive.OrderComparison.Arc
