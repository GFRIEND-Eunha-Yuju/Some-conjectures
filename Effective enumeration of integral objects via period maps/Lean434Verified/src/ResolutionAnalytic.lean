import ResolutionTest

/-!
# Analytic tests for horizontality after resolution (§6)

For each nonempty open in the test domain, take the reduced Zariski closure of the
supports of its image. A smooth integral open of this closure captures local germs of
the test with Zariski dense supports. Over that open, a surjective morphism locally
of finite type has a dominating component with nonempty smooth locus. Analytic local
sections there give lifts on a dense open of the test domain, even if its image lies
entirely in the exceptional locus. For a smooth analytic test the exceptional set of
this construction is locally contained in a proper analytic hypersurface. Removal of
this hypersurface in flag coordinates and closedness of the horizontal equations
give `horizontal_of_proper` without any regularity assumption downstairs. Given a
single-valued lift upstairs, `exists_horizontal_descent` constructs the downstairs
flag itself from connected fibres and countable fibre images. `exists_period_descent`
also gives finite discrete fibres under the finiteness assumption on the period map.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

namespace Positive.ResolutionAnalytic

variable {K : Type} [Field K] [CharZero K] {X R T : Scheme.{0}}
  {π : X ⟶ Sp K} {ρ : R ⟶ Sp K} {s : (Sp K).pt ℂ}
  {A : Type*} [TopologicalSpace A] [Plots A] {φ : A → π.An s} {D : Set A}

section Geometry

open Scheme.IdealSheafData

private theorem integral_smooth_open [AlgebraicGeometry.IsReduced X] [Nonempty X]
    (v : X ⟶ Sp K) [LocallyOfFiniteType v] :
    ∃ (T : Scheme.{0}) (j : T ⟶ X), IsOpenImmersion j ∧ IsIntegral T ∧ Smooth (j ≫ v) := by
  obtain ⟨U, hs, hd, _⟩ := ResolutionTest.dense_smooth_open v
  obtain ⟨b⟩ := hd.nonempty
  have hc := (U.ι ≫ v).isClopen_component_of_smooth
    (irreducibleComponent_mem_irreducibleComponents b)
  let C : U.toScheme.Opens := ⟨irreducibleComponent b, hc.isOpen⟩
  have : IrreducibleSpace C :=
    isIrreducible_iff_irreducibleSpace.mp (isIrreducible_irreducibleComponent (x := b))
  have : Smooth ((C.ι ≫ U.ι) ≫ v) := by rw [Category.assoc]; infer_instance
  exact ⟨_, C.ι ≫ U.ι, inferInstance, ((C.ι ≫ U.ι) ≫ v).isIntegral_of_smooth, this⟩

/-- Every nonempty test open admits a smooth integral locally closed piece of the target
through which the test factors locally at points meeting every nonempty open of the piece.
The piece may vary with the test open. No algebraicity of the test is assumed. -/
theorem smooth_piece [LocallyOfFiniteType π] (ho : IsOpen D) (hne : D.Nonempty)
    (hφ : HolOn φ D) :
    ∃ (T : Scheme.{0}) (t : T ⟶ X), IsImmersion t ∧ IsIntegral T ∧ Smooth (t ≫ π) ∧
      ∀ W : Set T, IsOpen W → W.Nonempty → ∃ Q : Set X, IsOpen Q ∧
        (∃ z ∈ D, (φ z).val.support ∈ Q) ∧ ∀ a ∈ D, (φ a).val.support ∈ Q →
          ∃ ψ : A → (t ≫ π).An s, HolAt ψ a ∧ t.an rfl ∘ ψ =ᶠ[𝓝 a] φ ∧
            (ψ a).val.support ∈ W := by
  let f := π.anSupport s ∘ φ
  let Z : Closeds X := ⟨closure (f '' D), isClosed_closure⟩
  let i := (vanishingIdeal Z).subschemeι
  have hi : range i = closure (f '' D) := by
    rw [range_subschemeι, coe_support_vanishingIdeal]
    rfl
  have hd : Dense (i ⁻¹' (f '' D)) := by
    intro z
    rw [i.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
      image_preimage_eq_range_inter, hi, inter_eq_right.mpr subset_closure, mem_preimage, ← hi]
    exact mem_range_self _
  have hn : Nonempty (vanishingIdeal Z).subscheme := by
    obtain ⟨a, ha⟩ := hne
    have hm : f a ∈ range i := hi.symm ▸ subset_closure (mem_image_of_mem f ha)
    exact ⟨hm.choose⟩
  obtain ⟨T, j, hj, hT, hs⟩ := integral_smooth_open (i ≫ π)
  let t := j ≫ i
  refine ⟨T, t, inferInstance, hT, by rw [show t = j ≫ i from rfl, Category.assoc]; exact hs, ?_⟩
  intro W hW hw
  have hop := j.isOpenEmbedding.isOpenMap W hW
  obtain ⟨_, ⟨b, hb, rfl⟩, a, ha, hfa⟩ := hd.inter_open_nonempty _ hop (hw.image j)
  obtain ⟨Q, hQ, he⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp hop
  have hqa : f a ∈ Q := by rw [hfa, ← mem_preimage, he]; exact ⟨b, hb, rfl⟩
  refine ⟨Q, hQ, ⟨a, ha, hqa⟩, ?_⟩
  clear a ha hqa hfa b hb
  intro a ha hqa
  have hf : ContinuousAt f a := (π.anSupport s).continuous.continuousAt.comp (hφ ha).continuousAt
  have hr : ∀ᶠ z in 𝓝 a, φ z ∈ range (t.an (π' := π) rfl) := by
    filter_upwards [ho.mem_nhds ha, hf.eventually (hQ.eventually_mem hqa)] with z hz hq
    rw [t.range_an_support]
    change f z ∈ range t
    have hz' : f z ∈ range i := hi.symm ▸ subset_closure (mem_image_of_mem f hz)
    obtain ⟨c, hcz⟩ := hz'
    have : c ∈ j '' W := by rw [← he, mem_preimage, hcz]; exact hq
    obtain ⟨d, _, rfl⟩ := this
    exact ⟨d, hcz⟩
  have : Nonempty ((t ≫ π).An s) := ⟨hr.self_of_nhds.choose⟩
  let ψ := Function.invFun (t.an (s := s) (π' := π) rfl) ∘ φ
  have heq : t.an rfl ∘ ψ =ᶠ[𝓝 a] φ := by
    filter_upwards [hr] with z hz
    exact Function.invFun_eq hz
  refine ⟨ψ, (t.regAt_an_comp_iff rfl).mp ((hφ ha).congr heq.symm), heq, ?_⟩
  have hfa : i (j (ψ a).val.support) = f a := congrArg (π.anSupport s) heq.self_of_nhds
  have hm : j (ψ a).val.support ∈ j '' W := by rw [← he, mem_preimage, hfa]; exact hqa
  obtain ⟨d, hd, heq'⟩ := hm
  rwa [← j.isOpenEmbedding.injective heq']

/-- Over an integral base in characteristic zero the pullback of a locally finite type
surjection contains a nonempty smooth family dominating an open of the base. -/
theorem smooth_refinement (u : T ⟶ Sp K) [LocallyOfFiniteType u] [IsIntegral T]
    (t : T ⟶ X) (p : R ⟶ X) [LocallyOfFiniteType p] [Surjective p] :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ T) (g : Y ⟶ R), Smooth f ∧ Nonempty Y ∧ f ≫ t = g ≫ p := by
  obtain ⟨C, i, hi, hC, _, hd⟩ := ResolutionTest.dominating_component (pullback.fst t p)
  let q := i ≫ pullback.fst t p
  have := LocallyOfFiniteType.isLocallyNoetherian u
  have : LocallyOfFinitePresentation q :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hq := ResolutionSubmersion.smoothAt_genericPoint (f := q) u hd
  let U := q.smoothLocus
  have hs : Smooth (U.ι ≫ q) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  have hn : Nonempty U := ⟨⟨genericPoint C, hq.2⟩⟩
  refine ⟨_, U.ι ≫ q, U.ι ≫ i ≫ pullback.snd t p, hs, hn, ?_⟩
  simp only [q, Category.assoc, pullback.condition]

end Geometry

section Lifting

variable {p : R ⟶ X}

/-- A holomorphic germ over the test point mapping to the given test germ. -/
def LiftsAt (wp : p ≫ π = ρ) (φ : A → π.An s) (a : A) : Prop :=
  ∃ ψ : A → ρ.An s, HolAt ψ a ∧ p.an wp ∘ ψ =ᶠ[𝓝 a] φ

omit [CharZero K] in
theorem isOpen_liftsAt (wp : p ≫ π = ρ) (φ : A → π.An s) : IsOpen {a | LiftsAt wp φ a} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨ψ, hψ, heq⟩
  filter_upwards [hψ.eventually, heq.eventuallyEq_nhds] with b hb he
  exact ⟨ψ, hb, he⟩

variable [LocallyOfFiniteType π] [LocallyOfFiniteType p] [Surjective p]

/-- On any nonempty test open, a Zariski open of the target meets the image and
all test germs over that open lift through `p`. -/
theorem local_lifts_on_piece (wp : p ≫ π = ρ) (ho : IsOpen D) (hne : D.Nonempty)
    (hφ : HolOn φ D) : ∃ Q : Set X, IsOpen Q ∧ (∃ z ∈ D, (φ z).val.support ∈ Q) ∧
      ∀ a ∈ D, (φ a).val.support ∈ Q → LiftsAt wp φ a := by
  obtain ⟨T, t, _, hT, hs, ht⟩ := smooth_piece ho hne hφ
  obtain ⟨Y, f, g, hf, hn, hfg⟩ := smooth_refinement (t ≫ π) t p
  obtain ⟨Q, hQ, hnQ, hloc⟩ := ht (range f) f.isOpenMap.isOpen_range (range_nonempty f)
  refine ⟨Q, hQ, hnQ, ?_⟩
  intro a ha hqa
  obtain ⟨ψ, hψ, he, hb⟩ := hloc a ha hqa
  obtain ⟨y, hy⟩ := (f.mem_range_an rfl (ψ a)).mpr hb
  obtain ⟨σ, hσ, _, hsec⟩ := (f.smoothAt _).exists_anSection (x := y) rfl
  rw [hy] at hσ hsec
  have wg : g ≫ ρ = f ≫ t ≫ π := by
    rw [← wp, ← Category.assoc, ← hfg, Category.assoc]
  have comm (b : (f ≫ t ≫ π).An s) : p.an wp (g.an wg b) = t.an rfl (f.an rfl b) := by
    apply Subtype.ext
    change p.pt (g.pt b.val) = t.pt (f.pt b.val)
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, hfg]
  refine ⟨g.an wg ∘ σ ∘ ψ, (g.regAt_an wg _).comp (hσ.comp hψ), ?_⟩
  filter_upwards [hsec.comp_tendsto hψ.continuousAt, he] with z hz hez
  change f.an rfl (σ (ψ z)) = ψ z at hz
  simpa only [Function.comp_apply, comm, hz] using hez

/-- Analytic tests lift locally on a relatively open dense subset, including tests
contained in the exceptional locus. Neither smoothness nor properness of `p` is needed. -/
theorem open_dense_local_lifts (wp : p ≫ π = ρ) (ho : IsOpen D) (hφ : HolOn φ D) :
    let L := {a ∈ D | LiftsAt wp φ a}
    IsOpen L ∧ D ⊆ closure L := by
  refine ⟨ho.inter (isOpen_liftsAt wp φ), fun a ha ↦ mem_closure_iff.mpr ?_⟩
  intro W hW hw
  obtain ⟨_, _, ⟨b, hb, hq⟩, hl⟩ := local_lifts_on_piece wp (hW.inter ho) ⟨a, hw, ha⟩
    (φ := φ) (fun _ h ↦ hφ h.2)
  exact ⟨b, hb.1, hb.2, hl b hb hq⟩

/-- On a smooth analytic test the failure of local lifting is locally contained in a
single proper analytic hypersurface. Take a principal open meeting the image of a
small connected ball and use the identity theorem on the ball. -/
theorem local_lifts_off_zero (wp : p ≫ π = ρ) {n : ℕ} {τ : Cn n → π.An s} {x : Cn n}
    (hτ : HolAt τ x) : ∃ h : Cn n → ℂ, AnalyticAt ℂ h x ∧ (∃ᶠ z in 𝓝 x, h z ≠ 0) ∧
      ∀ᶠ z in 𝓝 x, h z ≠ 0 → LiftsAt wp τ z := by
  obtain ⟨S, _, i, _, y, hy⟩ := (τ x).val.exists_affine
  have : Nonempty ((Sp S).pt ℂ) := ⟨y⟩
  let c := i.ptOpenChart
  have hx : (τ x).val ∈ c.target := i.ptOpenChart_target ▸ (show _ ∈ range i.pt from ⟨_, hy⟩)
  let q : Cn n → (Sp S).pt ℂ := c.symm ∘ Subtype.val ∘ τ
  have ht : HolAt (Subtype.val ∘ τ) x := regAt_subtype_val.comp hτ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hτ.eventually.and (ht.continuousAt.eventually (c.open_target.eventually_mem hx)))
  have hx' : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have he (z) (hz : z ∈ Metric.ball x r) : i (q z).support = (τ z).val.support :=
    congrArg Scheme.pt.support (c.right_inv (hball hz).2)
  obtain ⟨Q, hQ, ⟨b, hb, hQb⟩, hl⟩ := local_lifts_on_piece wp Metric.isOpen_ball ⟨x, hx'⟩
    (φ := τ) (fun _ hz ↦ (hball hz).1)
  have hmem : (q b).support ∈ i ⁻¹' Q := by rw [mem_preimage, he b hb]; exact hQb
  obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hmem
      (hQ.preimage i.continuous)
  let h := fun z ↦ (q z).toRingHom a
  have han : AnalyticOnNhd ℂ h (Metric.ball x r) := by
    intro z hz
    have hq : HolAt q z :=
      (c.symm_regAt (hball hz).2).comp (regAt_subtype_val.comp (hball hz).1)
    exact ((Sp.regAt_toRingHom_apply _ a).comp hq).analyticAt
  refine ⟨h, han x hx', ?_, ?_⟩
  · have hne : h b ≠ 0 := (Sp.complex_support_mem ..).mp ha
    intro hzero
    apply hne
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected hx' (hzero.mono fun _ hz ↦ not_not.mp hz) hb
  · filter_upwards [Metric.ball_mem_nhds x hr] with z hz hn
    apply hl z hz
    rw [← he z hz]
    exact hsub ((Sp.complex_support_mem ..).mpr hn)

end Lifting

section Horizontality

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {B : π.An s → Flag M} {O : Set (π.An s)} {p : R ⟶ X}
  {n : ℕ} {τ : Cn n → π.An s} {x : Cn n}

omit [CharZero K] [FiniteDimensional ℂ V] in
/-- Pull back a horizontal chart through a holomorphic factorization of germs. -/
private theorem horizontal_germ {Y : Type} [TopologicalSpace Y] [Plots Y]
    {r : Y → π.An s} {ψ : Cn n → Y} (hψ : HolAt ψ x) (he : r ∘ ψ =ᶠ[𝓝 x] τ)
    {m : ℕ} (c : Chart Y (Cn m)) (hc : ψ x ∈ c.source)
    (hh : Horizontal (fun z ↦ (B (r (c.symm z))).fil) (c (ψ x))) :
    Horizontal (fun z ↦ (B (τ z)).fil) x := by
  have ha : AnalyticAt ℂ (c ∘ ψ) x := ((c.regAt hc).comp hψ).analyticAt
  apply (hh.comp (φ := c ∘ ψ) (z := x) ha).congr
  filter_upwards [hψ.continuousAt.eventually (c.eventually_left_inv hc), he] with z hz hez
  exact congrArg (fun v ↦ (B v).fil) ((congrArg r hz).trans hez)

/-- One horizontal chart at each point of the indicated domain upstairs. -/
def HorizontalInCharts (G : ρ.An s → Flag M) (U : Set (ρ.An s)) : Prop :=
  ∀ b ∈ U, ∃ (m : ℕ) (c : Chart (ρ.An s) (Cn m)),
    b ∈ c.source ∧ Horizontal (fun z ↦ (G (c.symm z)).fil) (c b)

omit [CharZero K] [FiniteDimensional ℂ V] in
private theorem horizontal_at_lift (wp : p ≫ π = ρ)
    (hh : HorizontalInCharts (B ∘ p.an wp) (p.an wp ⁻¹' O)) (hx : τ x ∈ O)
    (hl : LiftsAt wp τ x) : Horizontal (fun z ↦ (B (τ z)).fil) x := by
  obtain ⟨ψ, hψ, he⟩ := hl
  rw [← he.self_of_nhds] at hx
  obtain ⟨_, c, hmem, hhor⟩ := hh (ψ x) hx
  exact horizontal_germ hψ he c hmem hhor

omit [CharZero K] in
/-- A version with only germ assumptions on the downstairs flag. The closure need only
hold at the point being tested, and the upstairs chart may depend on the lift. -/
theorem horizontal_of_dense_lifts (wp : p ≫ π = ρ)
    (hd : x ∈ closure {a | τ a ∈ O ∧ LiftsAt wp τ a})
    (hc : ContinuousAt (B ∘ τ) x)
    (ha : AnalyticAt ℂ (fun z ↦ (B (τ x)).chart (B (τ z))) x)
    (hh : HorizontalInCharts (B ∘ p.an wp) (p.an wp ⁻¹' O)) :
    Horizontal (fun z ↦ (B (τ z)).fil) x := by
  refine HorizontalDescent.horizontal_of_closure (F := B ∘ τ) hd hc ha ?_
  exact fun _ ha ↦ horizontal_at_lift wp hh ha.1 ha.2

/-- §6 on arbitrary local analytic tests. Horizontality upstairs and holomorphy of the
single tested flag germ suffice. No choice of local lift or test stratum is required. -/
theorem horizontal_of_resolution [LocallyOfFiniteType π] [LocallyOfFiniteType p] [Surjective p]
    (wp : p ≫ π = ρ) (ho : IsOpen O) (hτ : HolAt τ x) (hx : τ x ∈ O)
    (hc : ContinuousAt (B ∘ τ) x)
    (ha : AnalyticAt ℂ (fun z ↦ (B (τ x)).chart (B (τ z))) x)
    (hh : HorizontalInCharts (B ∘ p.an wp) (p.an wp ⁻¹' O)) :
    Horizontal (fun z ↦ (B (τ z)).fil) x := by
  obtain ⟨U, hu, hu', hxu⟩ := mem_nhds_iff.mp
    (hτ.eventually.and (hτ.continuousAt.eventually (ho.eventually_mem hx)))
  have hd := (open_dense_local_lifts wp hu' (φ := τ) (fun _ hz ↦ (hu hz).1)).2 hxu
  refine horizontal_of_dense_lifts wp ?_ hc ha hh
  refine closure_mono ?_ hd
  exact fun _ hz ↦ ⟨(hu hz.1).2, hz.2⟩

private theorem analytic_vector_off_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {g : Cn n → F} {h : Cn n → ℂ}
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt g y) (ha : AnalyticAt ℂ h x)
    (hn : ∃ᶠ y in 𝓝 x, h y ≠ 0) (hf : ∀ᶠ y in 𝓝 x, h y ≠ 0 → AnalyticAt ℂ g y) :
    AnalyticAt ℂ g x := by
  have scalar (L : F →L[ℂ] ℂ) : AnalyticAt ℂ (L ∘ g) x := by
    refine Q478.Res.analyticAt_of_continuous_off_zero ?_ ha hn ?_
    · exact hc.mono fun _ hy ↦ L.continuous.continuousAt.comp hy
    · exact hf.mono fun _ hy hne ↦ (L.analyticAt _).comp (hy hne)
  let e := (Module.finBasis ℂ F).equivFunL
  apply ContDiffAt.analyticAt
  rw [← e.comp_contDiffAt_iff, contDiffAt_pi]
  intro i
  exact (scalar ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)).contDiffAt

/-- A continuous tested flag is automatically holomorphic and horizontal if its
pullback is horizontal. The removable set is constructed from the given test. -/
theorem horizontal_of_continuous [LocallyOfFiniteType π] [LocallyOfFiniteType p] [Surjective p]
    (wp : p ≫ π = ρ) (ho : IsOpen O) (hτ : HolAt τ x) (hx : τ x ∈ O)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt (B ∘ τ) y)
    (hh : HorizontalInCharts (B ∘ p.an wp) (p.an wp ⁻¹' O)) :
    Horizontal (fun z ↦ (B (τ z)).fil) x := by
  obtain ⟨h, han, hn, hl⟩ := local_lifts_off_zero wp hτ
  have hhood : ∀ᶠ y in 𝓝 x, B (τ y) ∈ (B (τ x)).hood :=
    hc.self_of_nhds.eventually (B (τ x)).hood_mem_nhds
  refine horizontal_of_resolution wp ho hτ hx hc.self_of_nhds ?_ hh
  refine analytic_vector_off_zero ?_ han hn ?_
  · filter_upwards [hc, hhood] with z hz hm
    exact ((B (τ x)).continuousOn_chart.continuousAt
      ((B (τ x)).open_hood.mem_nhds hm)).comp (f := B ∘ τ) hz
  · filter_upwards [hl, hhood, hτ.continuousAt.eventually (ho.eventually_mem hx)]
      with z hz hm hO hne
    exact Horizontal.analyticAt_chart (F := B ∘ τ) (B := B (τ x))
      (horizontal_at_lift wp hh hO (hz hne)) hm

omit [CharZero K] in
theorem HorizontalInCharts.continuousOn {G : ρ.An s → Flag M} {U : Set (ρ.An s)}
    (hh : HorizontalInCharts G U) : ContinuousOn G U := by
  intro b hb
  obtain ⟨_, c, hmem, hhor⟩ := hh b hb
  have hu := Horizontal.continuousAt (F := G ∘ c.symm) hhor
  apply ContinuousAt.continuousWithinAt
  apply (hu.comp (f := c) (c.continuousAt hmem)).congr
  filter_upwards [c.eventually_left_inv hmem] with z hz
  exact congrArg G hz

omit [CharZero K] in
/-- Descent of continuity for the actual flag by the quotient topology over `O`. -/
theorem continuousOn_of_proper [IsProper p] [Surjective p] (wp : p ≫ π = ρ) (ho : IsOpen O)
    (hh : HorizontalInCharts (B ∘ p.an wp) (p.an wp ⁻¹' O)) : ContinuousOn B O := by
  have hsur : Function.Surjective (p.an (s := s) wp) :=
    fun b ↦ (p.mem_range_an wp b).mpr (p.surjective _)
  have hq := ((p.isProperMap_an wp).isClosedMap.isQuotientMap
    (p.continuous_an wp) hsur).restrictPreimage_isOpen ho
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  exact hh.continuousOn.domRestrict

/-- §6 for a proper surjection. The set map `B` needs no continuity, holomorphy
or horizontality hypothesis downstairs. Every local analytic test is allowed. -/
theorem horizontal_of_proper [LocallyOfFiniteType π] [IsProper p] [Surjective p]
    (wp : p ≫ π = ρ) (ho : IsOpen O) (hτ : HolAt τ x) (hx : τ x ∈ O)
    (hh : HorizontalInCharts (B ∘ p.an wp) (p.an wp ⁻¹' O)) :
    Horizontal (fun z ↦ (B (τ z)).fil) x := by
  have hcont := continuousOn_of_proper wp ho hh
  refine horizontal_of_continuous wp ho hτ hx ?_ hh
  filter_upwards [hτ.eventually, hτ.continuousAt.eventually (ho.eventually_mem hx)] with z hz hm
  exact (hcont.continuousAt (ho.mem_nhds hm)).comp hz.continuousAt

/-- One only needs Hausdorff separation on the flag space. On the compact image
of a fibre there are enough continuous real functions to separate points. -/
private theorem fibre_image_singleton {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {S : Set Y} (hk : IsCompact S) (hc : _root_.IsPreconnected S) (hn : S.Countable) :
    S.Subsingleton := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hk
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hc
  have : Countable S := hn.to_subtype
  apply (subsingleton_coe S).mp
  refine ⟨fun a b ↦ ?_⟩
  by_contra hne
  obtain ⟨u, hu, hdiff⟩ := separatesPoints_continuous_of_t35Space hne
  apply hdiff
  exact Q478.Res.countableConnectedImage isPreconnected_univ (show Continuous u from hu)
    ((countable_range u).mono (image_subset_range _ _))
    (mem_image_of_mem u (mem_univ a)) (mem_image_of_mem u (mem_univ b))

/-- §6 after single-valued continuation upstairs. Countability of the fibre images
is enough to construct the lift downstairs, uniquely on `O`. Holomorphy and
horizontality are tested on every local holomorphic plot of the singular base. -/
theorem exists_horizontal_descent [LocallyOfFiniteType π] [IsProper p] [Surjective p]
    (wp : p ≫ π = ρ) (ho : IsOpen O) {G : ρ.An s → Flag M}
    (hh : HorizontalInCharts G (p.an wp ⁻¹' O))
    (hf : ∀ b ∈ O, _root_.IsPreconnected (p.an wp ⁻¹' {b}))
    (hn : ∀ b ∈ O, (G '' (p.an wp ⁻¹' {b})).Countable) :
    ∃ B : π.An s → Flag M, EqOn (B ∘ p.an wp) G (p.an wp ⁻¹' O) ∧
      ContinuousOn B O ∧ ResolutionTest.PlotHolomorphic B O ∧
      (∀ {m : ℕ} (φ : Cn m → π.An s) (a : Cn m), HolAt φ a → φ a ∈ O →
        Horizontal (fun z ↦ (B (φ z)).fil) a) ∧
      ∀ H : π.An s → Flag M, EqOn (H ∘ p.an wp) G (p.an wp ⁻¹' O) → EqOn H B O := by
  have hsur : Function.Surjective (p.an (s := s) wp) :=
    fun b ↦ (p.mem_range_an wp b).mpr (p.surjective _)
  let σ := Function.surjInv hsur
  let B := G ∘ σ
  have he : EqOn (B ∘ p.an wp) G (p.an wp ⁻¹' O) := by
    intro y hy
    let b := p.an wp y
    have hc : ContinuousOn G (p.an wp ⁻¹' {b}) :=
      hh.continuousOn.mono (preimage_mono (singleton_subset_iff.mpr hy))
    have hk := (p.isProperMap_an wp).isCompact_preimage (isCompact_singleton (x := b))
    exact fibre_image_singleton (hk.image_of_continuousOn hc) ((hf b hy).image G hc) (hn b hy)
      ⟨σ b, Function.surjInv_eq hsur b, rfl⟩ ⟨y, rfl, rfl⟩
  have hb : HorizontalInCharts (B ∘ p.an wp) (p.an wp ⁻¹' O) := by
    intro y hy
    obtain ⟨m, c, hmem, hhor⟩ := hh y hy
    refine ⟨m, c, hmem, hhor.congr ?_⟩
    have hcy : c.symm (c y) ∈ p.an wp ⁻¹' O := by rwa [c.left_inv hmem]
    filter_upwards [(c.symm_regAt (c.map_source hmem)).continuousAt.eventually
      ((ho.preimage (p.continuous_an wp)).eventually_mem hcy)] with z hz
    exact congrArg (fun F : Flag M ↦ F.fil) (he hz).symm
  refine ⟨B, he, continuousOn_of_proper wp ho hb, ?_,
    fun _ _ hφ ha ↦ horizontal_of_proper wp ho hφ ha hb, ?_⟩
  · intro m φ a hφ ha
    have h := horizontal_of_proper wp ho hφ ha hb
    exact ⟨Horizontal.continuousAt (F := B ∘ φ) h,
      Horizontal.analyticAt_chart (F := B ∘ φ) h (B (φ a)).mem_hood⟩
  · intro H hH b hb'
    obtain ⟨y, rfl⟩ := hsur b
    exact (hH (show y ∈ p.an wp ⁻¹' O from hb')).trans (he hb').symm

/-- Affine neighbourhoods suffice for closedness of complex points, even when the
scheme is not separated. This is only used to isolate points of finite fibres. -/
private theorem t1_complex_points (X : Scheme.{0}) : T1Space (X.pt ℂ) := by
  constructor
  intro x
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨S, _, i, _, z, rfl⟩ := y.exists_affine
  have he := i.isOpenEmbedding_pt
  have hcl : IsClosed (i.pt ⁻¹' {x}) := (subsingleton_singleton.preimage he.injective).isClosed
  exact mem_of_superset ((he.isOpenMap _ hcl.isOpen_compl).mem_nhds
    (mem_image_of_mem _ (show z ∈ (i.pt ⁻¹' {x})ᶜ from hy))) (image_preimage_subset i.pt {x}ᶜ)

/-- A single-valued lift of the pulled-back period map through a countable-orbit
quotient descends on `O`. Finiteness is imposed only on the original period map. -/
theorem exists_period_descent [LocallyOfFiniteType π] [IsProper p] [Surjective p]
    (wp : p ≫ π = ρ) (ho : IsOpen O) {G : ρ.An s → Flag M}
    (hh : HorizontalInCharts G (p.an wp ⁻¹' O))
    (hf : ∀ b ∈ O, _root_.IsPreconnected (p.an wp ⁻¹' {b}))
    {P : Type*} (period : π.An s → P) (q : Flag M → P)
    (hq : EqOn (q ∘ G) (period ∘ p.an wp) (p.an wp ⁻¹' O))
    (horbit : ∀ b ∈ O, (q ⁻¹' {period b}).Countable)
    (hfin : ∀ d, (O ∩ period ⁻¹' {d}).Finite) :
    ∃ B : π.An s → Flag M, EqOn (B ∘ p.an wp) G (p.an wp ⁻¹' O) ∧ EqOn (q ∘ B) period O ∧
      ContinuousOn B O ∧ ResolutionTest.PlotHolomorphic B O ∧
      (∀ {m : ℕ} (φ : Cn m → π.An s) (a : Cn m), HolAt φ a → φ a ∈ O →
        Horizontal (fun z ↦ (B (φ z)).fil) a) ∧
      ∀ d, (O ∩ B ⁻¹' {d}).Finite ∧ _root_.IsDiscrete (O ∩ B ⁻¹' {d}) := by
  have hn (b) (hb : b ∈ O) : (G '' (p.an wp ⁻¹' {b})).Countable := by
    apply (horbit b hb).mono
    rintro _ ⟨y, hy, rfl⟩
    change p.an wp y = b at hy
    subst b
    exact hq (show y ∈ p.an wp ⁻¹' O from hb)
  obtain ⟨B, he, hc, ha, hh', _⟩ := exists_horizontal_descent wp ho hh hf hn
  have hp : EqOn (q ∘ B) period O := by
    intro b hb
    obtain ⟨y, rfl⟩ := (p.mem_range_an wp b).mpr (p.surjective _)
    exact (congrArg q (he (show y ∈ p.an wp ⁻¹' O from hb))).trans (hq hb)
  refine ⟨B, he, hp, hc, ha, hh', fun d ↦ ?_⟩
  have ht : (O ∩ B ⁻¹' {d}).Finite := by
    apply (hfin (q d)).subset
    rintro b ⟨hb, hd⟩
    exact ⟨hb, (hp hb).symm.trans (congrArg q hd)⟩
  have := t1_complex_points X
  exact ⟨ht, ht.isDiscrete⟩

/-- The analytic-test strengthening of `ResolutionTest.horizontal_of_smooth_locus`.
The test need not come from an algebraic morphism or meet the smooth locus of `X`. -/
theorem horizontal_of_smooth_locus [AlgebraicGeometry.IsReduced X] [LocallyOfFiniteType π]
    (ho : IsOpen O) (hB : ResolutionTest.PlotHolomorphic B O)
    (hh : ResolutionTest.HorizontalOnSmooth B O) (hτ : HolAt τ x) (hx : τ x ∈ O) :
    Horizontal (fun z ↦ (B (τ z)).fil) x := by
  obtain ⟨hc, ha⟩ := hB τ x hτ hx
  let H := {a | Horizontal (fun z ↦ (B (τ z)).fil) a}
  refine HorizontalDescent.horizontal_of_closure (F := B ∘ τ) (d := H) ?_ hc ha (fun _ h ↦ h)
  apply mem_closure_iff_nhds.mpr
  intro W hW
  obtain ⟨U, hu, hu', hxu⟩ := mem_nhds_iff.mp (inter_mem hW
    (hτ.eventually.and (hτ.continuousAt.eventually (ho.eventually_mem hx))))
  obtain ⟨T, t, _, _, hs, ht⟩ := smooth_piece hu' ⟨x, hxu⟩ (φ := τ) (fun _ hz ↦ (hu hz).2.1)
  obtain ⟨_, _, ⟨a, hau, hq⟩, hl⟩ := ht univ isOpen_univ univ_nonempty
  obtain ⟨ψ, hψ, he, _⟩ := hl a hau hq
  obtain ⟨c, hmem⟩ := ((t ≫ π).smoothAt _).exists_anChart (x := ψ a)
  have hm : (t.an rfl ∘ ψ) a ∈ O := he.self_of_nhds.symm ▸ (hu hau).2.2
  exact ⟨a, (hu hau).1, horizontal_germ hψ he c hmem
    (ResolutionTest.horizontal_of_smooth_locus rfl ho hB hh hm c hmem)⟩

end Horizontality

end Positive.ResolutionAnalytic
end
