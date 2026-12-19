import WindowGerms
import ResolutionAnalytic

/-!
# Horizontal period germs on finite pullbacks (§4.1)

Test on the composite of a new inverse chart with the map to the original
atlas. Resolution and analytic descent apply to this plot even when its whole
image lies in the singular locus. Finiteness is used only to retain discrete
fibres in `LiftGerm.pullbackFinite`.
-/

noncomputable section
open Filter Set Topology AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

namespace Positive.PathGeneration

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V}

/-- The scalar probes defining holomorphic flags detect analyticity of the
entire flag coordinate vector, by finite-dimensional linear coordinates. -/
theorem analyticAt_flag_chart {n : ℕ} {F : Cn n → Flag M} {a : Cn n}
    (hF : HolAt F a) {B : Flag M} (hb : F a ∈ B.hood) :
    AnalyticAt ℂ (fun z ↦ B.chart (F z)) a := by
  let e := (Module.finBasis ℂ (M.steps → Op V)).equivFun.toContinuousLinearEquiv
  have h : AnalyticAt ℂ (fun z ↦ e (B.chart (F z))) a := by
    apply analyticAt_pi_iff.mpr
    intro i
    let l : StrongDual ℂ (M.steps → Op V) :=
      (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    exact ((flag_probe_hol (B, l) hb).comp hF).analyticAt
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using (e.symm.toContinuousLinearMap.analyticAt _).comp h

/-- Totalizing a lift preserves its holomorphy at each point of its open domain. -/
theorem LiftGerm.hol_extend {A P : Type} [TopologicalSpace A] [Plots A]
    [TopologicalSpace P] [Plots P] {x : A} (L : LiftGerm P x) {y : A} (hy : y ∈ L.dom) :
    HolAt L.extend y :=
  (regAt_restrict (x := (⟨y,hy⟩ : L.dom)) (L.isOpen.mem_nhds hy)).mp
    (L.hol_restrict (Subset.refl _) ⟨y,hy⟩)

variable {X Y : SchFT ℂ} {b : Y.ratPt}

/-- No separate analytic-coordinate assumption is needed for the resolution test. -/
theorem LiftGerm.plotHolomorphic (L : LiftGerm (Flag M) b) :
    ResolutionTest.PlotHolomorphic (π := Y.π) (s := Sp.pt (.id ℂ)) L.extend L.dom := by
  intro n φ a hφ ha
  have h := (L.hol_extend ha).comp hφ
  exact ⟨h.continuousAt, analyticAt_flag_chart h (mem_of_mem_nhds (L.extend (φ a)).hood_mem_nhds)⟩

omit [FiniteDimensional ℂ V] in
/-- A single coordinate test at each smooth point is enough downstairs. -/
theorem ChartHorizontal.onSmooth {O : Set Y.ratPt} {q : Y.ratPt → Flag M}
    (hh : ChartHorizontal O q) :
    ResolutionTest.HorizontalOnSmooth (π := Y.π) (s := Sp.pt (.id ℂ)) q O := by
  intro y hy hs
  obtain ⟨c, hc⟩ := hs.exists_anChart (x := y)
  exact ⟨_, c, hc, hh c (c y) (c.map_source hc) (by rwa [c.left_inv hc])⟩

/-- Arbitrary holomorphic pullback in smooth coordinates, including plots
supported on the singular locus. Only the original atlas must be reduced. -/
theorem LiftGerm.chartHorizontal_comp_of_smooth [AlgebraicGeometry.IsReduced Y.X]
    (L : LiftGerm (Flag M) b)
    (hh : ResolutionTest.HorizontalOnSmooth (π := Y.π) (s := Sp.pt (.id ℂ)) L.extend L.dom)
    {A : Type} [TopologicalSpace A] [Plots A] {p : A → Y.ratPt} {D : Set A}
    (hp : ∀ x ∈ D, HolAt p x) (hm : MapsTo p D L.dom) :
    ChartHorizontal D (L.extend ∘ p) := by
  intro n c z hz hd
  exact ResolutionAnalytic.horizontal_of_smooth_locus L.isOpen L.plotHolomorphic hh
    ((hp _ hd).comp (c.symm_regAt hz)) (hm hd)

/-- Pullback to a finite normalization of a closed subatlas. The smooth-locus
hypothesis refers to the original lift only. No incidence or dominance is required. -/
theorem LiftGerm.chartHorizontal_pullbackFinite_of_smooth [AlgebraicGeometry.IsReduced Y.X]
    (f : X ⟶ Y) [IsFinite f.hom] (x : X.ratPt) (L : LiftGerm (Flag M) (f.pt x))
    (hh : ResolutionTest.HorizontalOnSmooth (π := Y.π) (s := Sp.pt (.id ℂ)) L.extend L.dom) :
    ChartHorizontal (LiftGerm.pullbackFinite f x L).dom (LiftGerm.pullbackFinite f x L).extend := by
  rw [LiftGerm.extend_pullbackFinite]
  exact L.chartHorizontal_comp_of_smooth hh (fun y _ ↦ f.regAt_pt y) (fun _ h ↦ h)

open Scheme.IdealSheafData in
/-- The reduction induces a global analytic chart. This allows the original
atlas in the chart formulation to carry nilpotents. -/
private theorem exists_reduced_chart (Y : SchFT ℂ) :
    ∃ T : SchFT ℂ, AlgebraicGeometry.IsReduced T.X ∧
      ∃ c : Chart T.ratPt Y.ratPt, c.source = univ ∧ c.target = univ := by
  let I := vanishingIdeal (⊤ : TopologicalSpace.Closeds Y.X)
  let i := I.subschemeι
  have hi : IsSFT i := {}
  let T : SchFT ℂ := ⟨I.subscheme, i ≫ Y.π⟩
  have ran : Set.range i = univ := by
    unfold i I
    rw [range_subschemeι, coe_support_vanishingIdeal]
    rfl
  have sur : Function.Surjective (i.an (s := Sp.pt (.id ℂ)) (π' := Y.π) rfl) := by
    rw [← Set.range_eq_univ, i.range_an_support, ran, preimage_univ]
  let e : T.ratPt ≃ₜ Y.ratPt :=
    (isHomeomorph_iff_isEmbedding_surjective.mpr ⟨i.isEmbedding_an rfl, sur⟩).homeomorph
  have he (y : Y.ratPt) : HolAt e.symm y := by
    apply (i.regAt_an_comp_iff (π' := Y.π) rfl).mp
    change HolAt (fun z ↦ e (e.symm z)) y
    simpa only [Homeomorph.apply_symm_apply] using (regAt_id (k := .hol) (x := y))
  exact ⟨T, inferInstance, RegChart.ofHomeomorph e (i.regAt_an rfl) he, rfl, rfl⟩

/-- Chart horizontality of a holomorphic flag is preserved by arbitrary
holomorphic maps into a finite-type complex atlas, including nonreduced atlases. -/
theorem ChartHorizontal.comp {O : Set Y.ratPt} {q : Y.ratPt → Flag M}
    (hh : ChartHorizontal O q) (ho : IsOpen O) (hq : HolOn q O)
    {A : Type} [TopologicalSpace A] [Plots A] {p : A → Y.ratPt} {D : Set A}
    (hp : HolOn p D) (hm : MapsTo p D O) : ChartHorizontal D (q ∘ p) := by
  obtain ⟨T, hT, e, hs, ht⟩ := exists_reduced_chart Y
  have es (x) : x ∈ e.source := by rw [hs]; exact mem_univ _
  have et (y) : y ∈ e.target := by rw [ht]; exact mem_univ _
  have hq' : ResolutionTest.PlotHolomorphic (π := T.π) (s := Sp.pt (.id ℂ))
      (q ∘ e) (e ⁻¹' O) := by
    intro m φ a hφ ha
    have h : HolAt ((q ∘ e) ∘ φ) a := ((hq ha).comp (e.regAt (es _))).comp hφ
    exact ⟨h.continuousAt, analyticAt_flag_chart h (mem_of_mem_nhds (q (e (φ a))).hood_mem_nhds)⟩
  have hh' : ChartHorizontal (e ⁻¹' O) (q ∘ e) := by
    intro m d a ha hO
    exact hh (e.symm.trans d) a ⟨ha, es _⟩ hO
  have ho' : IsOpen (e ⁻¹' O) :=
    ho.preimage (continuous_iff_continuousAt.mpr fun x ↦ e.continuousAt (es x))
  intro n c z hz hD
  have hφ : HolAt (e.symm ∘ p ∘ c.symm) z :=
    (e.symm_regAt (et _)).comp ((hp hD).comp (c.symm_regAt hz))
  have ha : (e.symm ∘ p ∘ c.symm) z ∈ e ⁻¹' O := by
    rw [mem_preimage, Function.comp_apply, e.right_inv (et _)]
    exact hm hD
  have h := ResolutionAnalytic.horizontal_of_smooth_locus ho' hq'
    (ChartHorizontal.onSmooth (Y := T) hh') hφ ha
  simpa only [Function.comp_apply, e.right_inv (et _)] using h

/-- Directly supplies the composite formula used on the selected component. -/
theorem LiftGerm.chartHorizontal_pt (f : X ⟶ Y) (L : LiftGerm (Flag M) b)
    (hh : ChartHorizontal L.dom L.extend) :
    ChartHorizontal (f.pt ⁻¹' L.dom) (L.extend ∘ f.pt) :=
  ChartHorizontal.comp (Y := Y) hh L.isOpen (fun _ hy ↦ L.hol_extend hy)
    (fun y _ ↦ f.regAt_pt y) (fun _ h ↦ h)

/-- The complete family of horizontality inputs for the selected component. -/
theorem chartHorizontal_component (f : X ⟶ Y) (L : ∀ y : Y.ratPt, LiftGerm (Flag M) y)
    (hh : ∀ y, ChartHorizontal (L y).dom (L y).extend) :
    ∀ i, ChartHorizontal (f.pt ⁻¹' (L (f.pt i)).dom) ((L (f.pt i)).extend ∘ f.pt) :=
  fun i ↦ (L (f.pt i)).chartHorizontal_pt f (hh _)

/-- The `ChartHorizontal` interface of `WindowGerms`, preserved by finite pullback. -/
theorem LiftGerm.chartHorizontal_pullbackFinite
    (f : X ⟶ Y) [IsFinite f.hom] (x : X.ratPt) (L : LiftGerm (Flag M) (f.pt x))
    (hh : ChartHorizontal L.dom L.extend) :
    ChartHorizontal (LiftGerm.pullbackFinite f x L).dom (LiftGerm.pullbackFinite f x L).extend := by
  rw [LiftGerm.extend_pullbackFinite]
  exact L.chartHorizontal_pt f hh

section DenseTests
open Q478.Hodge.HodgeGrading Positive.HodgeAdapter
variable {A : Type} [TopologicalSpace A] [Plots A] {O : Set A} {q : A → Flag M}

/-- Only the first-order Griffiths condition on a dense set, in one smooth
coordinate system per tested point. No lift of a section or rank bound is input. -/
def DenseTransverse (O : Set A) (q : A → Flag M) : Prop :=
  ∃ D : Set A, D ⊆ O ∧ O ⊆ closure D ∧ ∀ y ∈ D, ∃ (m : ℕ) (d : Chart A (Cn m)),
    y ∈ d.source ∧ HorizontalAt (fun z ↦ (q (d.symm z)).fil) (d y)

/-- Analytic flag coordinates supply the projections. Transfer the derivative
test to the requested coordinates and take the closure there. -/
theorem DenseTransverse.chartHorizontal (ht : DenseTransverse O q) (hq : HolOn q O) :
    ChartHorizontal O q := by
  obtain ⟨D, hsub, hd, hh⟩ := ht
  intro n c z hz ho
  have hcl := c.open_source.inter_closure ⟨c.map_target hz, hd ho⟩
  have hzc := mem_closure_image (c.continuousAt (c.map_target hz)) hcl
  rw [c.right_inv hz] at hzc
  have hf := (hq ho).comp (c.symm_regAt hz)
  refine HorizontalDescent.horizontal_of_closure (F := q ∘ c.symm) hzc hf.continuousAt
    (analyticAt_flag_chart hf (mem_of_mem_nhds (q (c.symm z)).hood_mem_nhds)) ?_
  rintro _ ⟨y, ⟨hy, hdy⟩, rfl⟩
  obtain ⟨m, d, hys, htest⟩ := hh y hdy
  have hg : HolAt (q ∘ d.symm) (d y) :=
    (hq (show d.symm (d y) ∈ O by rw [d.left_inv hys]; exact hsub hdy)).comp
      (d.symm_regAt (d.map_source hys))
  have hood := ((q ∘ d.symm) (d y)).hood_mem_nhds
  have hproj := HorizontalDescent.projectedAt_of_chart (F := q ∘ d.symm)
    (hg.continuousAt.eventually hood) (analyticAt_flag_chart hg (mem_of_mem_nhds hood))
  have hc : HolAt c.symm (c y) := c.symm_regAt (c.map_source hy)
  have hs : c.symm (c y) ∈ d.source := by rwa [c.left_inv hy]
  have hor := hproj.horizontal htest
  rw [← c.left_inv hy] at hor
  apply (hor.comp (φ := d ∘ c.symm) (z := c y) (((d.regAt hs).comp hc).analyticAt)).congr
  filter_upwards [hc.continuousAt.eventually (d.eventually_left_inv hs)] with w hw
  exact congrArg (fun v ↦ (q v).fil) hw

end DenseTests

section Branches
open Scheme.IdealSheafData

/-- One horizontal coordinate chart at each smooth point of each reduced
irreducible component, on the part where the original representative is defined. -/
def LiftGerm.BranchHorizontal (L : LiftGerm (Flag M) b) : Prop :=
  ∀ Z : TopologicalSpace.Closeds Y.X, (Z : Set Y.X) ∈ irreducibleComponents Y.X →
    let i := (vanishingIdeal Z).subschemeι
    let j := i.an (π' := Y.π) (s := Sp.pt (.id ℂ)) rfl
    ResolutionTest.HorizontalOnSmooth (π := i ≫ Y.π) (s := Sp.pt (.id ℂ))
      (L.extend ∘ j) (j ⁻¹' L.dom)

/-- It suffices to test first derivatives on dense subsets of the original
branches. Density is relative to the domain on each branch. -/
theorem LiftGerm.BranchHorizontal.of_dense (L : LiftGerm (Flag M) b)
    (ht : ∀ Z : TopologicalSpace.Closeds Y.X, (Z : Set Y.X) ∈ irreducibleComponents Y.X →
      let i := (vanishingIdeal Z).subschemeι
      let j := i.an (π' := Y.π) (s := Sp.pt (.id ℂ)) rfl
      DenseTransverse (j ⁻¹' L.dom) (L.extend ∘ j)) : L.BranchHorizontal := by
  intro Z hZ
  let i := (vanishingIdeal Z).subschemeι
  let j := i.an (π' := Y.π) (s := Sp.pt (.id ℂ)) rfl
  have hq : HolOn (L.extend ∘ j) (j ⁻¹' L.dom) :=
    fun y hy ↦ (L.hol_extend hy).comp (i.regAt_an rfl y)
  have hor : ChartHorizontal (j ⁻¹' L.dom) (L.extend ∘ j) := (ht Z hZ).chartHorizontal hq
  change ResolutionTest.HorizontalOnSmooth (π := i ≫ Y.π) (s := Sp.pt (.id ℂ)) (L.extend ∘ j) (j ⁻¹' L.dom)
  intro y hy hs
  obtain ⟨c, hc⟩ := hs.exists_anChart (x := y)
  exact ⟨_, c, hc, hor c (c y) (c.map_source hc) (by rwa [c.left_inv hc])⟩

/-- Each neighbourhood in the *test coordinates* contains a point where the
plot germ factors through a reduced branch. Resolve on that branch, then extend
by closedness of the horizontal equations. The test may lie in an intersection
of singular loci of several branches. -/
theorem LiftGerm.horizontal_plot_of_branches (L : LiftGerm (Flag M) b)
    (hh : L.BranchHorizontal) {n : ℕ} {τ : Cn n → Y.ratPt} {x : Cn n}
    (hτ : HolAt τ x) (hx : τ x ∈ L.dom) :
    Horizontal (fun z ↦ (L.extend (τ z)).fil) x := by
  obtain ⟨hc, ha⟩ := L.plotHolomorphic τ x hτ hx
  let H := {a | Horizontal (fun z ↦ (L.extend (τ z)).fil) a}
  refine HorizontalDescent.horizontal_of_closure (F := L.extend ∘ τ) (d := H) ?_
    hc ha (fun _ h ↦ h)
  apply mem_closure_iff_nhds.mpr
  intro W hW
  obtain ⟨U, hu, hu', hxu⟩ := mem_nhds_iff.mp (inter_mem hW
    (hτ.eventually.and (hτ.continuousAt.eventually (L.isOpen.eventually_mem hx))))
  obtain ⟨T, t, _, hT, _, ht⟩ := ResolutionAnalytic.smooth_piece (π := Y.π)
    (s := Sp.pt (.id ℂ)) hu' ⟨x, hxu⟩ (φ := τ) (fun _ hz ↦ (hu hz).2.1)
  obtain ⟨_, _, ⟨a, hau, hqa⟩, hl⟩ := ht univ isOpen_univ univ_nonempty
  obtain ⟨ψ, _, he, _⟩ := hl a hau hqa
  have hirr : IsIrreducible (range t) := by
    simpa only [image_univ] using (IrreducibleSpace.isIrreducible_univ T).image t
      t.continuous.continuousOn
  obtain ⟨S, hS, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hirr
  let Z : TopologicalSpace.Closeds Y.X := ⟨S, isClosed_of_mem_irreducibleComponents _ hS⟩
  let i := (vanishingIdeal Z).subschemeι
  let j := i.an (π' := Y.π) (s := Sp.pt (.id ℂ)) rfl
  have hi : range i = S := by
    unfold i
    rw [range_subschemeι, coe_support_vanishingIdeal]
    rfl
  have hr : ∀ᶠ z in 𝓝 a, τ z ∈ range j := by
    filter_upwards [he] with z hz
    rw [← hz, show range j = _ from i.range_an_support (π' := Y.π) (s := Sp.pt (.id ℂ)) rfl, hi]
    exact hsub (mem_range_self (f := t) (ψ z).val.support)
  have : Nonempty ((i ≫ Y.π).An (Sp.pt (.id ℂ))) := ⟨hr.self_of_nhds.choose⟩
  let σ := Function.invFun j ∘ τ
  have eq : j ∘ σ =ᶠ[𝓝 a] τ := hr.mono fun _ hz ↦ Function.invFun_eq hz
  have hσ : HolAt σ a := (i.regAt_an_comp_iff (π' := Y.π) rfl).mp
    ((hu hau).2.1.congr eq.symm)
  have hB : ResolutionTest.PlotHolomorphic (π := i ≫ Y.π) (s := Sp.pt (.id ℂ))
      (L.extend ∘ j) (j ⁻¹' L.dom) := by
    intro m φ w hφ hw
    exact L.plotHolomorphic (j ∘ φ) w ((i.regAt_an rfl _).comp hφ) hw
  have hm : σ a ∈ j ⁻¹' L.dom := by
    change (j ∘ σ) a ∈ L.dom
    rw [eq.self_of_nhds]
    exact (hu hau).2.2
  have h := ResolutionAnalytic.horizontal_of_smooth_locus
    (L.isOpen.preimage (i.continuous_an rfl)) hB (hh Z hS) hσ hm
  refine ⟨a, (hu hau).1, h.congr ?_⟩
  exact eq.mono fun _ hz ↦ congrArg (fun y ↦ (L.extend y).fil) hz

/-- Component input from the smooth parts of the original reduced branches. -/
theorem chartHorizontal_component_of_branches (f : X ⟶ Y)
    (L : ∀ y : Y.ratPt, LiftGerm (Flag M) y) (hh : ∀ y, (L y).BranchHorizontal) :
    ∀ i, ChartHorizontal (f.pt ⁻¹' (L (f.pt i)).dom) ((L (f.pt i)).extend ∘ f.pt) := by
  intro i n c z hz hd
  exact (L (f.pt i)).horizontal_plot_of_branches (hh _) ((f.regAt_pt _).comp (c.symm_regAt hz)) hd

/-- Finite pullback from branchwise transversality alone. -/
theorem LiftGerm.chartHorizontal_pullbackFinite_of_branches
    (f : X ⟶ Y) [IsFinite f.hom] (x : X.ratPt) (L : LiftGerm (Flag M) (f.pt x))
    (hh : L.BranchHorizontal) :
    ChartHorizontal (LiftGerm.pullbackFinite f x L).dom (LiftGerm.pullbackFinite f x L).extend := by
  rw [LiftGerm.extend_pullbackFinite]
  intro n c z hz hd
  exact L.horizontal_plot_of_branches hh ((f.regAt_pt _).comp (c.symm_regAt hz)) hd

end Branches

end Positive.PathGeneration

#print axioms Positive.PathGeneration.DenseTransverse.chartHorizontal
#print axioms Positive.PathGeneration.LiftGerm.BranchHorizontal.of_dense
#print axioms Positive.PathGeneration.LiftGerm.horizontal_plot_of_branches
#print axioms Positive.PathGeneration.chartHorizontal_component_of_branches
#print axioms Positive.PathGeneration.LiftGerm.chartHorizontal_pullbackFinite_of_branches
#print axioms Positive.PathGeneration.analyticAt_flag_chart
#print axioms Positive.PathGeneration.LiftGerm.plotHolomorphic
#print axioms Positive.PathGeneration.LiftGerm.chartHorizontal_comp_of_smooth
#print axioms Positive.PathGeneration.LiftGerm.chartHorizontal_pullbackFinite_of_smooth
#print axioms Positive.PathGeneration.ChartHorizontal.comp
#print axioms Positive.PathGeneration.chartHorizontal_component
#print axioms Positive.PathGeneration.LiftGerm.chartHorizontal_pullbackFinite
end
