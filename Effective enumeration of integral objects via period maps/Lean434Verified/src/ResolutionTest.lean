import ResolutionSubmersion
import ResolutionGlue

/-!
# Pulling a resolution back to a smooth test variety (§4.1)

A test morphism need not meet the locus on which the resolution is an isomorphism.
Instead we select a component of the fibre product through a point over the generic
point of the test variety. We put the reduced structure on it and resolve its smooth
locus. The resulting projection is projective and surjective. Its smooth locus has
open dense image on complex points. In `horizontal_of_smooth_locus` we also construct
the first resolution locally and extend horizontality on it before descending.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter Topology TopologicalSpace Set
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive.ResolutionSubmersion

namespace Positive.ResolutionTest

variable {K : Type} [Field K] {X R T Y : Scheme.{0}}

section Geometry

open Scheme.IdealSheafData OAI.NumberTheory.Transcendence

/-- A single reduced irreducible component dominates the irreducible base.
There is no irreducibility or reducedness assumption on the total space. -/
theorem dominating_component [IrreducibleSpace T] (a : Y ⟶ T) [Surjective a] :
    ∃ (C : Scheme.{0}) (i : C ⟶ Y), IsClosedImmersion i ∧ IsIntegral C ∧
      range i ∈ irreducibleComponents Y ∧ DenseRange (i ≫ a) := by
  obtain ⟨z, hz⟩ := a.surjective (genericPoint T)
  have hZ := irreducibleComponent_mem_irreducibleComponents z
  let Z : Closeds Y := ⟨irreducibleComponent z, isClosed_of_mem_irreducibleComponents _ hZ⟩
  let i := (vanishingIdeal Z).subschemeι
  have hi : range i = irreducibleComponent z := by
    rw [range_subschemeι, coe_support_vanishingIdeal]
    rfl
  refine ⟨_, i, inferInstance, integral_vanishingIdeal (s := Z) hZ.1, hi.symm ▸ hZ, ?_⟩
  have hm : z ∈ range i := hi.symm ▸ mem_irreducibleComponent
  obtain ⟨c, hc⟩ := hm
  have h : {genericPoint T} ⊆ range (i ≫ a) :=
    singleton_subset_iff.mpr ⟨c, by rw [Scheme.Hom.comp_apply, hc, hz]⟩
  intro x
  exact closure_mono h (by rw [genericPoint_closure]; exact mem_univ x)

variable [CharZero K]

/-- The reduced structure alone gives the dense smooth open in characteristic zero. -/
theorem dense_smooth_open [AlgebraicGeometry.IsReduced X] (v : X ⟶ Sp K)
    [LocallyOfFiniteType v] : ∃ U : X.Opens, Smooth (U.ι ≫ v) ∧ DenseRange U.ι ∧
      ∀ x ∈ range U.ι, v.SmoothAt x := by
  have : LocallyOfFinitePresentation v :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ‹_›
  have hd : DenseRange v.smoothLocus.ι := by
    unfold DenseRange
    rw [v.smoothLocus.range_ι]
    exact v.dense_smoothLocus_of_perfectField
  have hs : Smooth (v.smoothLocus.ι ≫ v) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  refine ⟨v.smoothLocus, hs, hd, ?_⟩
  rw [v.smoothLocus.range_ι]
  exact fun x hx ↦ ⟨v.fpAt x, Scheme.Hom.mem_smoothLocus.mp hx⟩

/-- Resolve the smooth locus of an integral quasi-projective scheme. The model
is integral since it contains this irreducible dense open. -/
theorem resolve_integral [IsIntegral X] (v : X ⟶ Sp K) [IsQuasiProjective v] :
    ∃ (U : X.Opens) (M : Resolution.Model (U.ι ≫ v)) (c : M.Y ⟶ X),
      M.Resolves U.ι v c ∧ Surjective c ∧ IsIntegral M.Y := by
  have := IsQuasiProjective.locallyOfFiniteType v
  obtain ⟨U, hs, hd, _⟩ := dense_smooth_open v
  obtain ⟨M, c, r, hc⟩ := Q478.Res.Glue.resolve_open U.ι v hs hd
  have : Nonempty U := hd.nonempty
  have : IrreducibleSpace U := U.ι.isOpenEmbedding.irreducibleSpace
  have : IrreducibleSpace M.Y := by
    have h := (IrreducibleSpace.isIrreducible_univ U).image M.j M.j.continuous.continuousOn
    rw [image_univ] at h
    have h' := h.closure
    rw [M.dense.closure_range] at h'
    exact (irreducibleSpace_def _).mpr h'
  have := Smooth.isReduced M.π
  exact ⟨U, M, c, r, hc, isIntegral_of_irreducibleSpace_of_isReduced _⟩

/-- Resolve a dominating component of the pullback, keeping the actual map to the
fibre product. Its image is the full component, even over the exceptional locus. -/
theorem resolved_pullback [IrreducibleSpace T] (u : T ⟶ Sp K) [IsQuasiProjective u]
    (t : T ⟶ X) (p : R ⟶ X) [IsProjective p] [Surjective p] :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ pullback t p), IsIntegral Y ∧
      Smooth ((q ≫ pullback.fst t p) ≫ u) ∧ IsProjective q ∧
      range q ∈ irreducibleComponents ↥(pullback t p : Scheme.{0}) ∧
      Surjective (q ≫ pullback.fst t p) := by
  let a := pullback.fst t p
  obtain ⟨C, i, hi, hC, hcomp, hd⟩ := dominating_component a
  have := IsProjective.of_isClosedImmersion i
  have := IsProjective.isQuasiProjective i
  have := IsProjective.isQuasiProjective a
  obtain ⟨_, M, c, r, hc, hM⟩ := resolve_integral (i ≫ a ≫ u)
  have := r.projective
  have : IsDominant (i ≫ a) := ⟨hd⟩
  have := IsProjective.isProper (i ≫ a)
  have : Surjective (i ≫ a) := inferInstance
  refine ⟨M.Y, c ≫ i, hM, ?_, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, r.over]
    infer_instance
  · have he : range (c ≫ i) = range i := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨c y, rfl⟩
      · rintro ⟨x, rfl⟩
        obtain ⟨y, rfl⟩ := c.surjective x
        exact ⟨y, rfl⟩
    rwa [he]
  · rw [Category.assoc]
    infer_instance

/-- On a connected quasi-projective smooth test, the resolved component has a
Zariski-open dense submersion locus. Its complex points and their image in the
test variety are both open dense in the analytic topology. -/
theorem resolved_submersion [ConnectedSpace T] (u : T ⟶ Sp K) [Smooth u]
    [IsQuasiProjective u] (t : T ⟶ X) (p : R ⟶ X) [IsProjective p] [Surjective p]
    (s : (Sp K).pt ℂ) :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ pullback t p),
      let f := q ≫ pullback.fst t p
      let U := {y : Y | f.SmoothAt y}
      let D := {y : (f ≫ u).An s | f.SmoothAt y.val.support}
      IsIntegral Y ∧ Smooth (f ≫ u) ∧ range q ∈ irreducibleComponents ↥(pullback t p : Scheme.{0}) ∧
      IsProjective f ∧ Surjective f ∧ IsOpen U ∧ Dense U ∧
      IsOpen D ∧ Dense D ∧ IsOpen (f.an rfl '' D) ∧ Dense (f.an rfl '' D) := by
  have := u.isIntegral_of_smooth
  obtain ⟨Y, q, hY, hs, hq, hr, hf⟩ := resolved_pullback u t p
  let f := q ≫ pullback.fst t p
  have := IsProjective.isProper f
  have hd := f.surjective.denseRange
  have ho : IsOpen {y : Y | f.SmoothAt y} :=
    isOpen_iff_mem_nhds.mpr fun _ hy ↦ Scheme.Hom.SmoothAt.eventually hy
  exact ⟨Y, q, hY, hs, hr, inferInstanceAs (IsProjective f), hf, ho,
    ho.dense ⟨_, smoothAt_genericPoint u hd⟩, smooth_image_open_dense (π := u) s rfl hd⟩

end Geometry

section Descent

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {π : X ⟶ Sp K} {ρ : R ⟶ Sp K} {u : T ⟶ Sp K}
  {s : (Sp K).pt ℂ} {n : ℕ} {x : u.An s}

omit [FiniteDimensional ℂ V] in
/-- One horizontal chart at the image suffices for a holomorphic plot. -/
private theorem horizontal_plot {A : Type} [TopologicalSpace A] [Plots A]
    {G : A → Flag M} {φ : Cn n → A} {a : Cn n} (hφ : HolAt φ a)
    {m : ℕ} (c : Chart A (Cn m)) (hc : φ a ∈ c.source)
    (hh : Horizontal (fun z ↦ (G (c.symm z)).fil) (c (φ a))) :
    Horizontal (fun z ↦ (G (φ z)).fil) a := by
  have ha : AnalyticAt ℂ (c ∘ φ) a := ((c.regAt hc).comp hφ).analyticAt
  apply (hh.comp (φ := c ∘ φ) (z := a) ha).congr
  filter_upwards [hφ.continuousAt.eventually (c.eventually_left_inv hc)] with z hz
  exact congrArg (fun b ↦ (G b).fil) hz

variable [CharZero K] {t : T ⟶ X} {p : R ⟶ X} {O : Set (π.An s)} {B : π.An s → Flag M}

/-- Descent from a projective resolution. The horizontal hypotheses concern only
that resolution, with one chart at each point over the local domain. No test-side
lifting, generic submersivity, or incidence with a smooth stratum is required. -/
theorem horizontal_of_resolution [Smooth u] [ConnectedSpace T] [IsQuasiProjective u]
    [IsProjective p] [Surjective p] (wt : t ≫ π = u) (wp : p ≫ π = ρ)
    (ho : IsOpen O) (hx : t.an wt x ∈ O) (e : Chart (u.An s) (Cn n)) (he : x ∈ e.source)
    (hc : ContinuousAt (B ∘ t.an wt ∘ e.symm) (e x))
    (ha : AnalyticAt ℂ (fun z ↦ (B (t.an wt x)).chart (B (t.an wt (e.symm z)))) (e x))
    (hh : ∀ b : ρ.An s, p.an wp b ∈ O → ∃ (m : ℕ) (c : Chart (ρ.An s) (Cn m)),
      b ∈ c.source ∧ Horizontal (fun z ↦ (B (p.an wp (c.symm z))).fil) (c b)) :
    Horizontal (fun z ↦ (B (t.an wt (e.symm z))).fil) (e x) := by
  have := u.isIntegral_of_smooth
  obtain ⟨Y, q, hY, _, hq, _, hsur⟩ := resolved_pullback u t p
  let f := q ≫ pullback.fst t p
  let g := q ≫ pullback.snd t p
  have := IsProjective.isProper f
  have hfg : f ≫ t = g ≫ p := by
    simp only [f, g, Category.assoc, pullback.condition]
  have wg : g ≫ ρ = f ≫ u := by
    rw [← wp, ← Category.assoc, ← hfg, Category.assoc, wt]
  have comm (y : (f ≫ u).An s) : t.an wt (f.an rfl y) = p.an wp (g.an wg y) := by
    apply Subtype.ext
    change t.pt (f.pt y.val) = p.pt (g.pt y.val)
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, hfg]
  refine horizontal_of_dominant (f := f) (π := u) (ρ := f ≫ u) rfl (f.surjective.denseRange)
    (F := B ∘ t.an wt) (ho.preimage (t.continuous_an wt)) hx e he hc ha ?_
  intro y _ hy m d hdy
  change t.an wt (f.an rfl y) ∈ O at hy
  rw [comm] at hy
  obtain ⟨_, c, hc', hh'⟩ := hh _ hy
  have hφ : HolAt (g.an wg ∘ d.symm) (d y) :=
    (g.regAt_an wg _).comp (d.symm_regAt (d.map_source hdy))
  have hφy : (g.an wg ∘ d.symm) (d y) = g.an wg y := by
    rw [Function.comp_apply, d.left_inv hdy]
  have h := horizontal_plot (G := B ∘ p.an wp) hφ c (by rw [hφy]; exact hc')
    (by rw [hφy]; exact hh')
  simpa only [Function.comp_apply, comm] using h

/-- Holomorphy of a local lift in the positive flag coordinates, tested on
holomorphic plots in the possibly singular analytification. -/
def PlotHolomorphic (B : π.An s → Flag M) (O : Set (π.An s)) : Prop :=
  ∀ {m : ℕ} (φ : Cn m → π.An s) (a : Cn m), HolAt φ a → φ a ∈ O →
    ContinuousAt (B ∘ φ) a ∧ AnalyticAt ℂ (fun z ↦ (B (φ a)).chart (B (φ z))) a

omit [CharZero K] in
/-- A local lift given in ambient complex coordinates satisfies the plot condition
by ordinary holomorphic pullback on the embedded subset. -/
theorem plotHolomorphic_of_embedded {g : π.An s → Cn n} {S : Set (Cn n)}
    {F : Cn n → Flag M} (ho : IsOpen O) (hg : HolOn g O) (hm : MapsTo g O S)
    (hF : Positive.HorizontalExtension.HolomorphicOn F S) : PlotHolomorphic (F ∘ g) O := by
  intro m φ a hφ ha
  have h : AnalyticAt ℂ (g ∘ φ) a := ((hg ha).comp hφ).analyticAt
  obtain ⟨U, hu, hu', hua⟩ := mem_nhds_iff.mp
    (h.eventually_analyticAt.and (hφ.continuousAt.eventually (ho.eventually_mem ha)))
  exact hF.pullback hu' (τ := g ∘ φ) (fun _ hz ↦ (hu hz).1)
    (fun _ hz ↦ hm (hu hz).2) hua

/-- Horizontality in one chart around each smooth point of the original lift. -/
def HorizontalOnSmooth (B : π.An s → Flag M) (O : Set (π.An s)) : Prop :=
  ∀ b ∈ O, π.SmoothAt b.val.support → ∃ (m : ℕ) (c : Chart (π.An s) (Cn m)),
    b ∈ c.source ∧ Horizontal (fun z ↦ (B (c.symm z)).fil) (c b)

omit [CharZero K] in
/-- Extend upstairs by closedness in a single chart. Only the preimage of the
smooth locus of the original scheme is required to be dense. -/
private theorem horizontal_above (wp : p ≫ π = ρ) (ho : IsOpen O)
    (hB : PlotHolomorphic B O) (hh : HorizontalOnSmooth B O)
    (hd : Dense {b : ρ.An s | π.SmoothAt (p.an wp b).val.support})
    {b : ρ.An s} (hb : p.an wp b ∈ O) (d : Chart (ρ.An s) (Cn n)) (hdb : b ∈ d.source) :
    Horizontal (fun z ↦ (B (p.an wp (d.symm z))).fil) (d b) := by
  have hcl := (d.open_source.inter (ho.preimage (p.continuous_an wp))).inter_closure
    ⟨⟨hdb, hb⟩, hd b⟩
  obtain ⟨hc, ha⟩ := hB (p.an wp ∘ d.symm) (d b)
    ((p.regAt_an wp _).comp (d.symm_regAt (d.map_source hdb)))
    (by rw [Function.comp_apply, d.left_inv hdb]; exact hb)
  refine Positive.HorizontalDescent.horizontal_of_closure (F := B ∘ p.an wp ∘ d.symm)
    (mem_closure_image (d.continuousAt hdb) hcl) hc ha ?_
  rintro _ ⟨z, ⟨⟨hdz, hz⟩, hs⟩, rfl⟩
  obtain ⟨_, c, hcz, hhor⟩ := hh _ hz hs
  have hp : HolAt (p.an wp ∘ d.symm) (d z) :=
    (p.regAt_an wp _).comp (d.symm_regAt (d.map_source hdz))
  have he : (p.an wp ∘ d.symm) (d z) = p.an wp z := by rw [Function.comp_apply, d.left_inv hdz]
  exact horizontal_plot (G := B) hp c (by rw [he]; exact hcz) (by rw [he]; exact hhor)

/-- The two resolutions in §4.1 on quasi-projective pieces. Build the first
from the target's smooth locus. Its inverse image is dense upstairs. -/
theorem horizontal_of_smooth_locus_qp [AlgebraicGeometry.IsReduced X] [IsQuasiProjective π]
    [Smooth u] [ConnectedSpace T] [IsQuasiProjective u] (wt : t ≫ π = u)
    (ho : IsOpen O) (hB : PlotHolomorphic B O) (hh : HorizontalOnSmooth B O)
    (hx : t.an wt x ∈ O) (e : Chart (u.An s) (Cn n)) (he : x ∈ e.source) :
    Horizontal (fun z ↦ (B (t.an wt (e.symm z))).fil) (e x) := by
  have := IsQuasiProjective.locallyOfFiniteType π
  obtain ⟨U, hs, hd, hsm⟩ := dense_smooth_open π
  obtain ⟨N, p, r, hp⟩ := Q478.Res.Glue.resolve_open U.ι π hs hd
  have := r.projective
  obtain ⟨_, _, _, _, _, hD⟩ := Q478.Res.Glue.analytic_resolution r s hd
  have hD' : Dense {b : N.π.An s | π.SmoothAt (p.an r.over b).val.support} :=
    hD.mono (fun _ hb ↦ hsm _ hb)
  obtain ⟨hc, ha⟩ := hB (t.an wt ∘ e.symm) (e x)
    ((t.regAt_an wt _).comp (e.symm_regAt (e.map_source he)))
    (by rw [Function.comp_apply, e.left_inv he]; exact hx)
  refine horizontal_of_resolution wt r.over ho hx e he hc ?_ ?_
  · simpa only [Function.comp_apply, e.left_inv he] using ha
  intro b hb
  obtain ⟨d, hdb⟩ := (N.π.smoothAt _).exists_anChart (x := b)
  exact ⟨_, d, hdb, horizontal_above r.over ho hB hh hD' hb d hdb⟩

omit [CharZero K] [FiniteDimensional ℂ V] in
/-- Restriction to an open immersion preserves horizontality on the smooth locus. -/
private theorem HorizontalOnSmooth.restrict [IsOpenImmersion p] (wp : p ≫ π = ρ)
    (hh : HorizontalOnSmooth B O) : HorizontalOnSmooth (B ∘ p.an wp) (p.an wp ⁻¹' O) := by
  intro b hb hs
  have hs' : π.SmoothAt (p.an wp b).val.support := by
    rw [p.support_an wp]
    apply Scheme.Hom.SmoothAt.of_open
    rw [wp]
    exact hs
  obtain ⟨_, c, hc, hh'⟩ := hh _ hb hs'
  obtain ⟨d, hd⟩ := hs.exists_anChart (x := b)
  have hφ : HolAt (p.an wp ∘ d.symm) (d b) :=
    (p.regAt_an wp _).comp (d.symm_regAt (d.map_source hd))
  exact ⟨_, d, hd, horizontal_plot (G := B) (φ := p.an wp ∘ d.symm) hφ c
    (by rw [Function.comp_apply, d.left_inv hd]; exact hc)
    (by rw [Function.comp_apply, d.left_inv hd]; exact hh')⟩

omit [CharZero K] in
/-- Inside the preimage of a chosen target open, take a connected affine
neighbourhood of the test point, using regularity of the smooth test scheme. -/
private theorem test_neighbourhood (u : T ⟶ Sp K) [Smooth u] (z : T)
    {W : T.Opens} (hz : z ∈ W) :
    ∃ A : T.Opens, z ∈ A ∧ A ≤ W ∧ IsAffine A ∧ IrreducibleSpace A := by
  have hi := u.isClopen_component_of_smooth (irreducibleComponent_mem_irreducibleComponents z)
  let C : T.Opens := ⟨irreducibleComponent z, hi.isOpen⟩
  obtain ⟨A, ha, hza, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show z ∈ W ⊓ C from ⟨hz, mem_irreducibleComponent⟩)
  refine ⟨A, hza, hsub.trans inf_le_left, ha, ?_⟩
  have hr : z ∈ range A.ι := by rwa [A.range_ι]
  have eq : A.ι ⁻¹' irreducibleComponent z = ⊤ := eq_top_iff.mpr fun y _ ↦ (hsub y.property).2
  rw [irreducibleSpace_def, ← eq]
  exact isIrreducible_irreducibleComponent.preimage A.ι.isOpenEmbedding
    ⟨z, mem_irreducibleComponent, hr⟩

/-- The test-variety step of §4.1. A local lift on a reduced scheme, holomorphic
on plots and horizontal at smooth points, is horizontal on every smooth algebraic
test, including tests contained in the singular locus. Both schemes may be
non-quasi-projective and disconnected. -/
theorem horizontal_of_smooth_locus [AlgebraicGeometry.IsReduced X] [LocallyOfFiniteType π]
    [Smooth u] (wt : t ≫ π = u) (ho : IsOpen O) (hB : PlotHolomorphic B O)
    (hh : HorizontalOnSmooth B O) (hx : t.an wt x ∈ O)
    (e : Chart (u.An s) (Cn n)) (he : x ∈ e.source) :
    Horizontal (fun z ↦ (B (t.an wt (e.symm z))).fil) (e x) := by
  obtain ⟨W, hW, hz, _⟩ := exists_isAffineOpen_mem_and_subset
    (show t x.val.support ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨A, hA, hAW, hAf, hAi⟩ := test_neighbourhood u x.val.support
    (show x.val.support ∈ t ⁻¹ᵁ W from hz)
  have : IsAffine W := hW
  have : IsQuasiProjective (W.ι ≫ π) := IsQuasiProjective.of_affine _
  have : IsQuasiProjective (A.ι ≫ u) := IsQuasiProjective.of_affine _
  let l := t.resLE W A hAW
  have wl : l ≫ W.ι ≫ π = A.ι ≫ u := by rw [Scheme.Hom.resLE_comp_ι_assoc, wt]
  let j := W.ι.an (π' := π) (s := s) rfl
  let i := A.ι.an (π' := u) (s := s) rfl
  have comm (b : (A.ι ≫ u).An s) : j (l.an wl b) = t.an wt (i b) := by
    apply Subtype.ext
    change W.ι.pt (l.pt b.val) = t.pt (A.ι.pt b.val)
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, Scheme.Hom.resLE_comp_ι]
  have hi : x ∈ range i := by
    unfold i
    rw [A.ι.range_an_support, A.range_ι]
    exact hA
  obtain ⟨b, hb⟩ := hi
  have : Nonempty ((A.ι ≫ u).An s) := ⟨b⟩
  let d := A.ι.anOpenChart (π' := u) (s := s) rfl
  have hdb : b ∈ d.source := by rw [show d.source = univ from rfl]; exact mem_univ _
  have hdx : d b = x := hb
  have hde : b ∈ (d.trans e).source := ⟨hdb, by change d b ∈ e.source; rwa [hdx]⟩
  have hB' : PlotHolomorphic (B ∘ j) (j ⁻¹' O) := by
    intro m φ a hφ ha
    exact hB (j ∘ φ) a ((W.ι.regAt_an rfl _).comp hφ) ha
  have hb' : l.an wl b ∈ j ⁻¹' O := by
    rw [mem_preimage, comm, hb]
    exact hx
  have h := horizontal_of_smooth_locus_qp wl (ho.preimage (W.ι.continuous_an rfl)) hB'
    (hh.restrict (p := W.ι) rfl) hb' (d.trans e) hde
  change Horizontal (fun z ↦ (B (j (l.an wl (d.symm (e.symm z))))).fil) (e (d b)) at h
  rw [hdx] at h
  have htx : e.symm (e x) ∈ d.target := by
    rw [e.left_inv he, ← hdx]
    exact d.map_source hdb
  apply h.congr
  filter_upwards [(e.symm.continuousAt (e.map_source he)).eventually
    (d.eventually_right_inv htx)] with z hz
  rw [comm]
  exact congrArg (fun a ↦ (B (t.an wt a)).fil) hz

end Descent

end Positive.ResolutionTest
end
