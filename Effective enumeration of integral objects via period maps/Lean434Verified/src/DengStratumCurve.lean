import DengSatCollars
import DengPullPresent
import DengExceptionalDivisor

/-!
# Testing a singular weight on a curve meeting the good locus

Pull the metric back in one frame, then change to arbitrary source frames.
The contact tests allow ramified discs; the growth test uses an equation of
the **reduced** inverse image. When the good locus pulls back to a dense open
on a smooth curve, its complement is finite and Cartier. Thus the infinite-stratum
tests in `generated_of_strata` are vacuous, giving one fixed twist for all powers
of the pulled-back line.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard

namespace Positive.Active.Deng.SatSingular
open Higgs.Plucker Kahler
open private good_frame from DengSatSingular

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

variable {C Z : SchFT ℂ} {D : Set Z.X} {A : Z.X.Line} {φ : Z.ratPt → ℝ}

/-- On values the pulled-back frame is literally precomposition, with no gauge factor. -/
theorem frame_pullback (μ : C ⟶ Z) {x : C.ratPt} {f : Z.ratPt → ℂ}
    (hf : (frames (Z.holLine cxPt A)).frame f (μ.pt x)) :
    (frames (C.holLine cxPt (μ.hom.lineMap A))).frame (f ∘ μ.pt) x := by
  obtain ⟨u, hu, rfl⟩ := hf
  obtain ⟨v, hv⟩ := MetricCocycle.algebraic_frame_pull μ A u
  refine ⟨v, (hv x).1 hu, funext fun p ↦ ?_⟩
  simpa only [Pi.one_apply, one_mul, comp_apply] using (hv p).2

/-- Contact is tested on the composed disc, including at critical points of `μ`.
The second summand is the change from the pulled-back frame to the test frame. -/
theorem Good.pullback (μ : C ⟶ Z) {x : C.ratPt}
    (h : Good (frames (Z.holLine cxPt A)) φ (μ.pt x)) :
    Good (frames (C.holLine cxPt (μ.hom.lineMap A))) (φ ∘ μ.pt) x := by
  intro g hg
  obtain ⟨f, hf⟩ := (frames (Z.holLine cxPt A)).cover (μ.pt x)
  obtain ⟨hs, hc⟩ := h f hf
  obtain ⟨ht, hd⟩ := good_frame (frame_pullback μ hf) g hg
  have hμ : HolAt μ.pt x := μ.regAt_pt x
  constructor
  · apply ((hs.comp hμ.smoothAt).add ht).congr
    exact .of_forall fun _ ↦ sub_add_sub_cancel _ _ _
  · intro γ hγ h₀
    subst x
    apply ((hc (μ.pt ∘ γ) (hμ.comp hγ) rfl).add (hd γ hγ rfl)).congr
    exact .of_forall fun _ ↦ sub_add_sub_cancel _ _ _

/-- Only the reduced inverse image needs to be Cartier. No multiplicities or
normal-crossing charts enter the slow-growth estimate. -/
theorem SlowAtEdge.pullback (μ : C ⟶ Z) (hd : IsClosed D) (hs : SlowAtEdge D A φ)
    (hc : (boundaryIdeal (μ.hom ⁻¹' D)).IsCartier) :
    SlowAtEdge (μ.hom ⁻¹' D) (μ.hom.lineMap A) (φ ∘ μ.pt) := by
  intro x hx
  obtain ⟨f, a, hf, ha⟩ := hs (μ.pt x) hx
  obtain ⟨b⟩ := equation_exists hc x
  exact ⟨f ∘ μ.pt, b, frame_pullback μ hf, ha.pullback_reduced hd a b⟩

variable [Smooth C.π] [IsProjective C.π]

/-- The fixed-twist conclusion also works on a disconnected smooth curve if
no component maps entirely into the bad locus. -/
theorem generated_pullback_curve (μ : C ⟶ Z) (hdim : topologicalKrullDim C.X ≤ 1)
    (hd : IsClosed D) (hdense : Dense (μ.hom ⁻¹' D)ᶜ)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) :
    ∃ T : C.X.Line, ∀ n : ℕ, (T * (μ.hom.lineMap A) ^ n).GloballyGenerated := by
  have he := hd.preimage μ.hom.continuous
  have hE : (μ.hom ⁻¹' D).Finite ∧ (boundaryIdeal (μ.hom ⁻¹' D)).IsCartier := by
    simpa only [compl_compl] using
      ExceptionalDivisor.curve_compl_of_dense (Y := C) hdim he.isOpen_compl hdense
  exact generated_of_strata (Z := C) he hE.2 (fun x hx ↦ (h (μ.pt x) hx).pullback μ)
    (hs.pullback μ hd hE.2) (fun _ _ _ hi hinf ↦ (hinf (hE.1.subset hi)).elim)

/-- A map from a smooth connected projective curve whose image is not contained
in the boundary tests approximation. Even a constant map into the good locus works. -/
theorem approximable_pullback_curve [ConnectedSpace C.X] (μ : C ⟶ Z)
    (hdim : topologicalKrullDim C.X ≤ 1) (hd : IsClosed D) (him : ¬ Set.range μ.hom ⊆ D)
    (h : ∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A)) φ y)
    (hs : SlowAtEdge D A φ) : Approximable (μ.hom.lineMap A) := by
  have hne : (μ.hom ⁻¹' D)ᶜ.Nonempty := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Set.not_subset.mp him
    exact ⟨x, hx⟩
  have := C.π.isIntegral_of_smooth
  have hdense := (hd.preimage μ.hom.continuous).isOpen_compl.dense hne
  obtain ⟨T, hT⟩ := generated_pullback_curve μ hdim hd hdense h hs
  have := IsProjective.isProper C.π
  have := QuasiCompact.compactSpace_of_compactSpace C.π
  have := quasiSeparatedSpace_of_quasiSeparated C.π
  exact Approximable.of_cofinal_twist (T := T) fun n ↦
    ⟨n, le_rfl, approximable_of_qEff (hT n).eff.qEff⟩

#print axioms frame_pullback
#print axioms Good.pullback
#print axioms SlowAtEdge.pullback
#print axioms generated_pullback_curve
#print axioms approximable_pullback_curve

end Positive.Active.Deng.SatSingular
end
