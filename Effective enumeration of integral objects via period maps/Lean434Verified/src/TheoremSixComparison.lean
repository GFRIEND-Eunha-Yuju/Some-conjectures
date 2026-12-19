import TheoremSixIsolated
import Mathlib.RingTheory.LocalRing.Length

/-!
# §6. From a given resolution to the smooth-locus model

The open of the given resolution may omit smooth points of the atlas. The
comparison is made over that very open. The second projection has smooth
target even when the original atlas is singular. We separate the geometry
of its fibres from the analytic continuation test.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Topology TopologicalSpace Filter Set
open scoped Manifold ContDiff
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.Active Positive.PathGeneration
open Positive.ResolutionFinite Positive.ResolutionArrows Positive.ResolutionAnalytic
open Positive.OrderComparison Positive.Resolved
namespace Positive.TheoremSix.Isolated
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section Open
variable {K : Type} [Field K] {X Z : Scheme.{0}} {π : X ⟶ Sp K}
    [LocallyOfFinitePresentation π] {i : Z ⟶ X} [IsOpenImmersion i]

/-- The open of a resolution embeds densely in the entire smooth locus. -/
theorem factor_open (hi : Smooth (i ≫ π)) (hd : DenseRange i) :
    ∃ k : Z ⟶ π.smoothLocus.toScheme, k ≫ π.smoothLocus.ι = i ∧ DenseRange k := by
  have ht : i ⁻¹ᵁ π.smoothLocus = ⊤ := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  have hs : range i ⊆ range π.smoothLocus.ι := by
    rw [π.smoothLocus.range_ι]
    rintro _ ⟨z,rfl⟩
    change z ∈ i ⁻¹ᵁ π.smoothLocus
    rw [ht]
    trivial
  let k := IsOpenImmersion.lift π.smoothLocus.ι i hs
  have e : k ≫ π.smoothLocus.ι = i := IsOpenImmersion.lift_fac ..
  refine ⟨k,e,?_⟩
  apply (Dense.preimage (show Dense (range i) from hd) π.smoothLocus.ι.isOpenMap).mono
  rintro z ⟨t,ht⟩
  exact ⟨t, π.smoothLocus.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply,e,ht])⟩
end Open

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}

/-- Both projections are projective surjections. The fixed model resolves
all of the smooth locus, while the common model resolves the given open. -/
structure Comparison (J : ComplexAtlas R) {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X}
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    (hr : L.Resolves i J.reduced.obj.π r) where
  P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)
  p : P.Y ⟶ J.reduced.obj.X
  hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p
  l : Z ⟶ P.Y
  cart : IsPullback l (𝟙 _) p i
  dense : DenseRange l
  T : Resolution.Model (i ≫ J.reduced.obj.π)
  a : T.Y ⟶ L.Y
  b : T.Y ⟶ P.Y
  cm : Common i J.reduced.obj.π r p L.j l T a b

/-- Use the affineness of the original chart, allowing nilpotents. -/
theorem compare_exists [IsAffine R.U] (hr : L.Resolves i J.reduced.obj.π r)
    (hd : DenseRange i) : Nonempty (Comparison J hr) := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : IsAffine J.reduced.obj.X := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have : IsQuasiProjective J.reduced.obj.π := IsQuasiProjective.of_affine _
  have := J.reduced_obj_isReduced
  have hs : Smooth (i ≫ J.reduced.obj.π) := by rw [← L.over]; infer_instance
  obtain ⟨k,hk,dk⟩ := factor_open hs hd
  have hu : DenseRange J.reduced.obj.π.smoothLocus.ι := by
    rw [DenseRange,J.reduced.obj.π.smoothLocus.range_ι]
    exact J.reduced.obj.π.dense_smoothLocus_of_perfectField
  have smooth : Smooth (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  obtain ⟨P,p,hp,_⟩ := resolve_open _ _ smooth hu
  have cart : IsPullback (k ≫ P.j) (𝟙 _) p i := by
    have h := (IsPullback.id_vert k).paste_horiz hp.isPullback
    rwa [hk] at h
  have dl : DenseRange (k ≫ P.j) := P.dense.comp dk P.j.continuous
  have := hp.projective
  have := hr.projective
  obtain ⟨T,a,b,h⟩ := common_resolution i J.reduced.obj.π hs hd r p L.j (k ≫ P.j)
    hr.isPullback cart L.dense dl
  exact ⟨⟨P,p,hp,_,cart,dl,T,a,b,h⟩⟩

namespace Comparison
variable {hr : L.Resolves i J.reduced.obj.π r} (C : Comparison J hr)

instance open_l : IsOpenImmersion C.l := MorphismProperty.of_isPullback C.cart.flip inferInstance

omit [IsOpenImmersion i] in
theorem left : C.T.Resolves L.j L.π C.a := by
  have h := C.cm.left
  rwa [hr.over] at h

omit [IsOpenImmersion i] in
theorem right : C.T.Resolves C.l C.P.π C.b := by
  have h := C.cm.right
  rwa [C.hp.over] at h

omit [IsOpenImmersion i] in
/-- Equality holds on the full common model, also on exceptional fibres. -/
theorem square : r.an (s := Sp.pt (.id ℂ)) hr.over ∘ C.a.an C.left.over =
    C.p.an C.hp.over ∘ C.b.an C.right.over := by
  funext x
  apply Subtype.ext
  change r.pt (C.a.pt x.val) = C.p.pt (C.b.pt x.val)
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, C.cm.comm]

omit [IsOpenImmersion i] in
theorem open_eq : Glue.locus C.l C.P.π (Sp.pt (.id ℂ)) =
    C.p.an C.hp.over ⁻¹' Glue.locus i J.reduced.obj.π (Sp.pt (.id ℂ)) := by
  have e : range C.l = C.p ⁻¹' range i := by
    simpa only [preimage_univ, image_univ] using
      Scheme.image_preimage_eq_of_isPullback C.cart.flip Set.univ
  unfold Glue.locus
  rw [e]
  rfl

/-- The fibres needed for transfer are compact, connected and locally path
connected, with no test on the singular points of the atlas. -/
theorem right_fibre (x : C.P.π.An (Sp.pt (.id ℂ))) :
    let F := C.b.an C.right.over ⁻¹' {x}
    IsCompact F ∧ _root_.IsConnected F ∧ LocallyPathConnectedSpace F ∧ PathConnectedSpace F := by
  have := C.right.projective
  have := IsProjective.isProper C.b
  have := IsQuasiProjective.locallyOfFiniteType C.P.π
  have := resolution_fibre_lpc C.b C.right.over x
  have h := connected_at_smooth C.right C.dense x (C.P.π.smoothAt _)
  have := isConnected_iff_connectedSpace.mp h
  exact ⟨(C.b.isProperMap_an C.right.over).isCompact_preimage isCompact_singleton,
    h,inferInstance,PathConnectedSpace.of_locallyPathConnectedSpace⟩

/-- On the precise preimage of the given open the right fibre is a singleton. -/
theorem unique_right (x : C.P.π.An (Sp.pt (.id ℂ)))
    (hx : C.p.an C.hp.over x ∈ Glue.locus i J.reduced.obj.π (Sp.pt (.id ℂ))) :
    ∃! y, C.b.an C.right.over y = x := by
  have := IsQuasiProjective.locallyOfFiniteType C.P.π
  obtain ⟨_,_,_,sur,inj,_⟩ := analytic_resolution C.right (Sp.pt (.id ℂ)) C.dense
  have hm : x ∈ Glue.locus C.l C.P.π (Sp.pt (.id ℂ)) := by rw [C.open_eq]; exact hx
  obtain ⟨y,hy⟩ := sur x
  exact ⟨y,hy,fun z hz ↦ inj (show C.b.an C.right.over z ∈ _ by rwa [hz])
    (show C.b.an C.right.over y ∈ _ by rwa [hy]) (hz.trans hy.symm)⟩
end Comparison

section Domain
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {period : J.obj.ratPt → Set (D.Domain b)}

/-- Pull the pure-domain lifts along a morphism of arbitrary differential rank. -/
theorem pull_pure {K : Type} [Field K] {X Y : Scheme.{0}} {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}
    {s : (Sp K).pt ℂ} {obs : π.An s → Set (D.Domain b)} [Smooth ρ]
    (j : Y ⟶ X) (wj : j ≫ π = ρ) (hl : Pure.AfterResolution D b Γ hΓ obs) :
    Pure.AfterResolution D b Γ hΓ (obs ∘ j.an wj) := by
  let := D.domainAction b Γ hΓ
  intro y
  obtain ⟨d,hd⟩ := (ρ.smoothAt y.val.support).hasDim_an (x := y)
  let ψ := j.an (s := s) wj ∘ d.symm
  have hψ : HolAt ψ (d y) := (j.regAt_an wj _).comp (d.symm_regAt (d.map_source hd))
  obtain ⟨_,c,hc,F,hF⟩ := hl (ψ (d y))
  have hreg := (c.regAt hc).comp hψ
  refine ⟨_,d,hd,F ∘ (c ∘ ψ),?_⟩
  filter_upwards [hreg.eventually,hreg.continuousAt.eventually hF,
    hψ.continuousAt.eventually (c.eventually_left_inv hc)] with z hz hf heq
  have hol : HolAt (F ∘ (c ∘ ψ)) z := hf.1.comp hz
  have hh := (horizontal_iff_griffiths (F := fun w ↦ (F w).val) hf.1.subtype_val).mpr hf.2.1
  refine ⟨hol,(horizontal_iff_griffiths (F := fun w ↦ (F ((c ∘ ψ) w)).val)
    hol.subtype_val).mp (hh.comp (φ := c ∘ ψ) (z := z) hz.analyticAt),?_⟩
  exact hf.2.2.trans (congrArg obs heq)

namespace Comparison
variable {hr : L.Resolves i J.reduced.obj.π r} (C : Comparison J hr)

omit [IsOpenImmersion i] in
/-- The two maps to the original period agree, including where neither is
an isomorphism. No test on any fibre is needed to reach this stage. -/
theorem pure_common (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    Pure.AfterResolution D b Γ hΓ (((period ∘ J.objPoints) ∘ C.p.an C.hp.over) ∘
      C.b.an C.right.over) := by
  rw [Function.comp_assoc, ← C.square, ← Function.comp_assoc]
  exact pull_pure C.a C.left.over hl
end Comparison

namespace Part
variable {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p} (C : Part I J f hp)

theorem pure (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ p.an hp.over)) :
    Pure.AfterResolution D b Γ hΓ (period ∘ C.toAtlas) := by
  rw [C.toAtlas_eq]
  exact pull_pure C.b C.overBase hl
end Part

section Rank
open Positive.PeriodDifferential
variable {A : Scheme.{0}} {π : A ⟶ Sp ℂ}
    {obs : π.An (Sp.pt (.id ℂ)) → Set (D.Domain b)} {n : ℕ}
    {c : Analytic.Chart (π.An (Sp.pt (.id ℂ))) (Cn n)} {F : Cn n → D.Domain b}

/-- The local lifting condition with the specified group, in one chart. -/
def BranchAt (D : Data W) (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (Γ : Subgroup (W ≃ₗ[ℝ] W))
    (hΓ : Γ ≤ realIsometries D.Q) (obs : π.An (Sp.pt (.id ℂ)) → Set (D.Domain b))
    (c : Analytic.Chart (π.An (Sp.pt (.id ℂ))) (Cn n)) (F : Cn n → D.Domain b) (a : Cn n) : Prop :=
  letI := D.domainAction b Γ hΓ
  ∀ᶠ z in 𝓝 a, HolAt F z ∧ HorizontalAt (fun w ↦ (F w).val.fil) z ∧
    MulAction.orbit Γ (F z) = obs (c.symm z)

/-- Here the differential is that of an actual branch in the pure domain. -/
def FullAt (D : Data W) (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V) (Γ : Subgroup (W ≃ₗ[ℝ] W))
    (hΓ : Γ ≤ realIsometries D.Q) (obs : π.An (Sp.pt (.id ℂ)) → Set (D.Domain b))
    (x : π.An (Sp.pt (.id ℂ))) : Prop :=
  ∃ (n : ℕ) (c : Analytic.Chart (π.An (Sp.pt (.id ℂ))) (Cn n)), x ∈ c.source ∧
    ∃ F : Cn n → D.Domain b, BranchAt D b Γ hΓ obs c F (c x) ∧
      invisible (fun z ↦ (F z).val.fil) (c x) = ⊥

/-- A representative in the prescribed pure domain, on an actual open
neighbourhood of the point in the modification. -/
structure Representative (D : Data W) (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V)
    (Γ : Subgroup (W ≃ₗ[ℝ] W)) (hΓ : Γ ≤ realIsometries D.Q)
    (obs : π.An (Sp.pt (.id ℂ)) → Set (D.Domain b)) (x : π.An (Sp.pt (.id ℂ))) where
  U : Set (π.An (Sp.pt (.id ℂ)))
  op : IsOpen U
  mem : x ∈ U
  F : π.An (Sp.pt (.id ℂ)) → D.Domain b
  hol : ∀ y ∈ U, HolAt F y
  hor : HorizontalInCharts (fun y ↦ (F y).val) U
  proj : letI := D.domainAction b Γ hΓ
         ∀ y ∈ U, MulAction.orbit Γ (F y) = obs y

theorem FullAt.representative {x : π.An (Sp.pt (.id ℂ))} (h : FullAt D b Γ hΓ obs x)
    {U : Set (π.An (Sp.pt (.id ℂ)))} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ L : Representative D b Γ hΓ obs x, L.U ⊆ U := by
  let := D.domainAction b Γ hΓ
  obtain ⟨n,c,hc,F,hF,_⟩ := h
  obtain ⟨S,hs,op,hm⟩ := mem_nhds_iff.mp hF
  let T := c.source ∩ c ⁻¹' S
  have ht : IsOpen T := c.continuousOn.isOpen_inter_preimage c.open_source op
  refine ⟨⟨T ∩ U,ht.inter ho,⟨⟨hc,hm⟩,hx⟩,F ∘ c,?_,?_,?_⟩,inter_subset_right⟩
  · exact fun _ hy ↦ (hs hy.1.2).1.comp (c.regAt hy.1.1)
  · intro y hy
    refine ⟨n,c,hy.1.1,?_⟩
    have h := (horizontal_iff_griffiths (F := fun z ↦ (F z).val)
      (hs hy.1.2).1.subtype_val).mpr (hs hy.1.2).2.1
    apply h.congr
    filter_upwards [c.open_target.eventually_mem (c.map_source hy.1.1)] with z hz
    simp only [Function.comp_apply,c.right_inv hz]
  · intro y hy
    have he := (hs hy.1.2).2.2
    rw [c.left_inv hy.1.1] at he
    exact he

/-- Chart equality is tested in the given orbit space. Full rank is obtained
by the constant rank theorem inside any smaller nonempty lifting chart. -/
theorem rank_patch {a : Cn n} {U : Set (π.An (Sp.pt (.id ℂ)))} {S : Set (Cn n)}
    (ho : IsOpen S) (ha : a ∈ S) (hs : S ⊆ c.target) (hu : MapsTo c.symm S U)
    (hf : ∀ d, _root_.IsDiscrete (U ∩ obs ⁻¹' {d})) (hl : BranchAt D b Γ hΓ obs c F a) :
    ∃ G : Set (Cn n), IsOpen G ∧ G.Nonempty ∧ G ⊆ S ∧
      ∀ x ∈ G, FullAt D b Γ hΓ obs (c.symm x) := by
  let := D.domainAction b Γ hΓ
  let f := fun z ↦ (F z).val
  let g := fun z ↦ (f a).chart (f z)
  have hb : ∀ᶠ z in 𝓝 a, f z ∈ (f a).hood :=
    (hl.self_of_nhds.1.subtype_val.continuousAt).eventually (f a).hood_mem_nhds
  obtain ⟨T,ht,ot,at'⟩ := mem_nhds_iff.mp ((ho.eventually_mem ha).and (hb.and hl))
  have hh (x) (hx : x ∈ T) : Horizontal (fun z ↦ (f z).fil) x :=
    (horizontal_iff_griffiths (F := f) (ht hx).2.2.1.subtype_val).mpr (ht hx).2.2.2.1
  have an (x) (hx : x ∈ T) : AnalyticAt ℂ g x := (hh x hx).analyticAt_chart (ht hx).2.1
  have disc (x) (hx : x ∈ T) : ∀ᶠ y in 𝓝 x, g y = g x → y = x := by
    have xt := hs (ht hx).1
    obtain ⟨O,hO,e⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp (hf (obs (c.symm x)))
      (c.symm x) ⟨hu (ht hx).1,rfl⟩
    have hxO : c.symm x ∈ O := inter_subset_left (s := O) (t := U ∩ obs ⁻¹' {obs (c.symm x)})
      (by rw [e]; exact mem_singleton _)
    filter_upwards [ot.eventually_mem hx,
      (c.symm_regAt xt).continuousAt.preimage_mem_nhds (hO.mem_nhds hxO)] with y hy hyo
    intro heq
    have ey : F y = F x := Subtype.ext ((f a).chart_injOn (ht hy).2.1 (ht hx).2.1 heq)
    have eq : c.symm y = c.symm x := by
      change c.symm y ∈ ({c.symm x} : Set _)
      rw [← e]
      refine ⟨hyo,hu (ht hy).1,?_⟩
      change obs (c.symm y) = obs (c.symm x)
      rw [← (ht hy).2.2.2.2, ← (ht hx).2.2.2.2, ey]
    exact (c.right_inv (hs (ht hy).1)).symm.trans ((congrArg c eq).trans (c.right_inv xt))
  obtain ⟨op,den⟩ := full_rank_open_dense (g := g) ot (fun x hx ↦ (an x hx).contDiffAt) disc
  obtain ⟨z,_,hz⟩ := mem_closure_iff.mp (den at') univ isOpen_univ (mem_univ _)
  refine ⟨_,op,⟨z,hz⟩,fun _ h ↦ (ht h.1).1,?_⟩
  rintro x ⟨hx,hr⟩
  have xt := hs (ht hx).1
  refine ⟨n,c,c.map_target xt,F,?_⟩
  rw [c.right_inv xt]
  refine ⟨(ot.eventually_mem hx).mono fun _ h ↦ (ht h).2.2,?_⟩
  rw [← chart_ker (F := f) (hh x hx) (ht hx).2.1, LinearMap.ker_eq_bot]
  exact full_rank_iff.mp hr

variable {X Y : Scheme.{0}} {ξ : X ⟶ Sp ℂ} {η : Y ⟶ Sp ℂ} {q : Y ⟶ X}
    {v : A ⟶ X} {o : ξ.An (Sp.pt (.id ℂ)) → Set (D.Domain b)}

/-- Lift analytic plots through a surjective morphism. No dominance of the
plot or intersection with the isomorphism open of q is required. -/
theorem plot_branch (wq : q ≫ ξ = η) (wv : v ≫ ξ = π)
    (hl : Pure.AfterResolution D b Γ hΓ (o ∘ q.an wq)) {a : Cn n}
    (ha : LiftsAt wq (v.an wv ∘ c.symm) a) :
    ∃ F : Cn n → D.Domain b, BranchAt D b Γ hΓ (o ∘ v.an wv) c F a := by
  let := D.domainAction b Γ hΓ
  obtain ⟨ψ,hψ,he⟩ := ha
  obtain ⟨_,d,hd,F,hF⟩ := hl (ψ a)
  have hreg := (d.regAt hd).comp hψ
  refine ⟨F ∘ (d ∘ ψ),?_⟩
  filter_upwards [hreg.eventually,hreg.continuousAt.eventually hF,
    hψ.continuousAt.eventually (d.eventually_left_inv hd),he] with z hz hf heq eq
  have hol : HolAt (F ∘ (d ∘ ψ)) z := hf.1.comp hz
  have hh := (horizontal_iff_griffiths (F := fun w ↦ (F w).val) hf.1.subtype_val).mpr hf.2.1
  refine ⟨hol,(horizontal_iff_griffiths (F := fun w ↦ (F ((d ∘ ψ) w)).val)
    hol.subtype_val).mp (hh.comp (φ := d ∘ ψ) (z := z) hz.analyticAt),?_⟩
  exact hf.2.2.trans (congrArg o ((congrArg (q.an wq) heq).trans eq))

/-- Pass from a surjective cover carrying lifts to generic full rank on a
smooth test with discrete observed fibres on an open dense set. The image
of the whole test may lie in the exceptional image of the cover. -/
theorem rank_on_test [Smooth π] [LocallyOfFiniteType ξ] [LocallyOfFiniteType q] [Surjective q]
    (wq : q ≫ ξ = η) (wv : v ≫ ξ = π) (hl : Pure.AfterResolution D b Γ hΓ (o ∘ q.an wq))
    {U : Set (π.An (Sp.pt (.id ℂ)))} (hu : IsOpen U) (hd : Dense U)
    (hf : ∀ d, _root_.IsDiscrete (U ∩ (o ∘ v.an wv) ⁻¹' {d})) :
    Dense (interior {y ∈ U | FullAt D b Γ hΓ (o ∘ v.an wv) y}) := by
  apply dense_iff_inter_open.mpr
  intro O hO hne
  obtain ⟨y,hyo,hyu⟩ := hd.inter_open_nonempty _ hO hne
  obtain ⟨d,hy⟩ := (π.smoothAt y.val.support).hasDim_an (x := y)
  let S := d.target ∩ d.symm ⁻¹' (O ∩ U)
  have ho : IsOpen S := d.continuousOn_symm.isOpen_inter_preimage d.open_target (hO.inter hu)
  have ne : S.Nonempty := ⟨d y,d.map_source hy,show d.symm (d y) ∈ O ∩ U by
    rw [d.left_inv hy]; exact ⟨hyo,hyu⟩⟩
  have hol : HolOn (v.an wv ∘ d.symm) S := fun _ h ↦ (v.regAt_an wv _).comp (d.symm_regAt h.1)
  obtain ⟨_,_,⟨a,ha,hq⟩,h⟩ := local_lifts_on_piece wq ho ne hol
  obtain ⟨F,hF⟩ := plot_branch wq wv hl (c := d) (h a ha hq)
  obtain ⟨G,og,⟨x,hx⟩,sub,hr⟩ := rank_patch ho ha inter_subset_left (fun _ h ↦ h.2.2) hf hF
  have op := d.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source og
    (sub.trans inter_subset_left)
  have hs : d.symm '' G ⊆ {y ∈ U | FullAt D b Γ hΓ (o ∘ v.an wv) y} := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(sub hz).2.2,hr z hz⟩
  exact ⟨d.symm x,(sub hx).2.1,interior_maximal hs op ⟨x,hx,rfl⟩⟩
end Rank

namespace Comparison
variable {hr : L.Resolves i J.reduced.obj.π r} (C : Comparison J hr)

omit [IsOpenImmersion i] in
/-- The generic rank step uses only the given resolution, even on a comparison
part supported entirely outside its isomorphism open. -/
theorem part_rank {f : I.obj ⟶ J.obj} [IsFinite f.hom] (A : Part I J f C.hp)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    Dense (interior {y ∈ A.W | FullAt D b Γ hΓ (period ∘ A.toAtlas) y}) := by
  have := IsQuasiProjective.locallyOfFiniteType C.P.π
  have := C.cm.onto_right
  have := C.right.projective
  have := IsProjective.isProper C.b
  obtain ⟨ho,hd,fin⟩ := A.fibres hf
  rw [A.toAtlas_eq] at fin ⊢
  exact rank_on_test C.right.over A.overBase (C.pure_common hl) ho hd (fun d ↦ (fin d).2)
end Comparison

section Topological
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {q : X → Y}
    {U : Set Y} {G : Set X}

/-- Over the injectivity open of a proper modification, the image of an
open set is open. This assertion is only used on the indicated open. -/
private theorem image_inside (hc : IsClosedMap q) (hs : Function.Surjective q)
    (ho : IsOpen U) (hi : InjOn q (q ⁻¹' U)) (hg : IsOpen G) (hgu : G ⊆ q ⁻¹' U) :
    IsOpen (q '' G) := by
  have eq : q '' G = U ∩ (q '' Gᶜ)ᶜ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨hgu hx,?_⟩
      rintro ⟨z,hz,he⟩
      exact hz (hi (show q z ∈ U by rw [he]; exact hgu hx) (hgu hx) he ▸ hx)
    · intro h
      obtain ⟨x,rfl⟩ := hs y
      exact ⟨x,by_contra fun hn ↦ h.2 ⟨x,hn,rfl⟩,rfl⟩
  rw [eq]
  exact ho.inter (hc _ hg.isClosed_compl).isOpen_compl

private theorem dense_above (hq : Continuous q) (hc : IsClosedMap q) (hs : Function.Surjective q)
    (ho : IsOpen U) (hi : InjOn q (q ⁻¹' U)) (hd : Dense (q ⁻¹' U))
    {W : Set Y} (hw : Dense W) : Dense (q ⁻¹' W) := by
  apply dense_iff_inter_open.mpr
  intro O hO hn
  have ne := hd.inter_open_nonempty _ hO hn
  have op := image_inside hc hs ho hi (hO.inter (ho.preimage hq)) inter_subset_right
  obtain ⟨_,⟨x,hx,rfl⟩,hxw⟩ := hw.inter_open_nonempty _ op (ne.image q)
  exact ⟨x,hx.1,hxw⟩
end Topological

section EtaleDescent
open IsLocalRing OAI.NumberTheory.Vojta.Geometry

-- Local length argument from ConeSmooth.lean, § Descent (private there).
-- Here we need pointwise cancellation, without surjectivity or constant dimension.
private theorem residue_length (R : Type) [CommRing R] [IsLocalRing R] :
    Module.length R (R ⧸ maximalIdeal R) = 1 := by
  rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
  exact maximalIdeal.isMaximal R

private theorem length_mod_square (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    Module.length R (R ⧸ (maximalIdeal R)^2) = embeddingDim R + 1 := by
  let m := maximalIdeal R
  have h : m^2 ≤ m := Ideal.pow_le_self two_ne_zero
  have e : Function.Exact m.cotangentToQuotientSquare (Submodule.factor h) := by
    intro z
    obtain ⟨r,rfl⟩ := (m^2).mkQ_surjective z
    rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hr
      exact ⟨m.toCotangent ⟨r,hr⟩,rfl⟩
    · rintro ⟨a,ha⟩
      obtain ⟨b,rfl⟩ := m.toCotangent_surjective a
      rw [Ideal.toCotangent_to_quotient_square, Submodule.mkQ_apply,
        Submodule.mkQ_apply, Submodule.Quotient.eq] at ha
      exact sub_sub_cancel b.val r ▸ m.sub_mem b.property (h ha)
  have hlen : Module.length R (CotangentSpace R) = embeddingDim R := by
    rw [Module.length_eq_of_surjective (R := ResidueField R) residue_surjective,
      Module.length_eq_finrank]
    rfl
  exact (Module.length_eq_add_of_exact _ _ m.cotangentToQuotientSquare_injective
    (Submodule.factor_surjective h) e).trans (congrArg₂ (· + ·) hlen (residue_length R))

private theorem regular_down {R S : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsRegularLocalRing S] (f : R →+* S) [IsLocalHom f]
    (hflat : f.Flat) (hft : f.EssFiniteType) (he : f.FormallyUnramified) :
    IsRegularLocalRing R := by
  let := f.toAlgebra
  have thisLocal : IsLocalHom (algebraMap R S) := ‹IsLocalHom f›
  have : Algebra.EssFiniteType R S := hft
  have : Algebra.FormallyUnramified R S := he
  have : Module.Flat R S := hflat
  have hm := Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)
  have hlen := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (A := R) S
    ((maximalIdeal R)^2)).toLinearEquiv.length_eq
  rw [length_baseChange, Ideal.map_pow, hm, residue_length, mul_one,
    length_mod_square, length_mod_square] at hlen
  have hedge : embeddingDim S = embeddingDim R := by
    exact Nat.succ.inj (by exact_mod_cast hlen)
  have : (maximalIdeal S).LiesOver (maximalIdeal R) :=
    ⟨Eq.symm (((local_hom_TFAE (algebraMap R S)).out 1 5).mp thisLocal)⟩
  have ht := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal R) (maximalIdeal S)
  rw [hm, Ideal.map_quotient_self, Ideal.height_bot, add_zero,
    (regular_iff S).mp inferInstance, hedge] at ht
  exact (regular_iff R).mpr ht.symm

/-- Smoothness on the complex atlas can be tested at any one étale lift. -/
theorem smooth_at_image {X Y : Scheme.{0}} (e : X ⟶ Y) [Etale e]
    (π : Y ⟶ Sp ℂ) [LocallyOfFinitePresentation π] (x : X) :
    e x ∈ π.smoothLocus ↔ (e ≫ π).SmoothAt x := by
  rw [Scheme.Hom.mem_smoothLocus]
  constructor
  · intro h
    exact (e.etaleAt x).smoothAt.comp ⟨π.fpAt _,h⟩
  · intro h
    have := LocallyOfFiniteType.isLocallyNoetherian π
    have : IsNoetherianRing (Y.Os (e x)) :=
      inferInstanceAs (IsNoetherianRing (Y.presheaf.stalk (e x)))
    have := Scheme.Hom.smoothAt_iff_regular.mp h
    have hs : π.SmoothAt (e x) := Scheme.Hom.smoothAt_iff_regular.mpr (regular_down (e.mapOs x)
      (Flat.stalkMap e x) (e.fpAt x).essFiniteType (e.etaleAt x).formal.formallyUnramified)
    exact hs.formal

theorem smooth_invariant (I : ComplexAtlas B) (z : B.R) :
    B.s z ∈ I.obj.π.smoothLocus ↔ B.t z ∈ I.obj.π.smoothLocus := by
  rw [smooth_at_image, smooth_at_image]
  exact iff_of_eq (congrArg (fun k : B.R ⟶ Sp ℂ ↦ k.SmoothAt z) I.compat)
end EtaleDescent

namespace Part
variable {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p} (A : Part I J f hp)

/-- These representatives have finite, hence discrete, fibres as maps
into the pure domain itself. Finiteness downstairs is the only test. -/
theorem finite_branch [IsFinite f.hom] (hf : ∀ d, (period ⁻¹' {d}).Finite)
    {x : A.N.π.An (Sp.pt (.id ℂ))} (L : Representative D b Γ hΓ (period ∘ A.toAtlas) x)
    (hL : L.U ⊆ A.W) (t : D.Domain b) :
    (L.U ∩ L.F ⁻¹' {t}).Finite ∧ _root_.IsDiscrete (L.U ∩ L.F ⁻¹' {t}) := by
  let := D.domainAction b Γ hΓ
  have := IsQuasiProjective.isSeparated A.N.π
  have fin : (L.U ∩ L.F ⁻¹' {t}).Finite := by
    apply ((A.fibres hf).2.2 (MulAction.orbit Γ t)).1.subset
    rintro y ⟨hy,ht⟩
    refine ⟨hL hy,?_⟩
    change L.F y = t at ht
    change (period ∘ A.toAtlas) y = MulAction.orbit Γ t
    rw [← L.proj _ hy,ht]
  exact ⟨fin,fin.isDiscrete⟩

/-- The arrow over the reduction is forced by the source square. Its target
square is forced by the monomorphism from the reduced atlas. -/
theorem reduced_arrow (l : B.R ⟶ R.R)
    (hs : l ≫ R.s = B.s ≫ f.hom) (ht : l ≫ R.t = B.t ≫ f.hom) :
    ∃ k : B.R ⟶ (AtlasReduction.atlas R).R,
      k ≫ AtlasReduction.arrow R = l ∧ k ≫ (AtlasReduction.atlas R).s = B.s ≫ A.g.hom ∧
      k ≫ (AtlasReduction.atlas R).t = B.t ≫ A.g.hom := by
  have eq : A.g.hom ≫ AtlasReduction.ι R.U = f.hom :=
    congrArg (fun j : I.obj ⟶ J.obj ↦ j.hom) A.factors
  have sq : l ≫ R.s = (B.s ≫ A.g.hom) ≫ AtlasReduction.ι R.U := by
    rw [Category.assoc,eq,hs]
  let k := (AtlasReduction.square R.s).lift l (B.s ≫ A.g.hom) sq
  have ke : k ≫ AtlasReduction.ι R.R = l := (AtlasReduction.square R.s).lift_fst ..
  refine ⟨k,ke,(AtlasReduction.square R.s).lift_snd ..,?_⟩
  apply (cancel_mono (AtlasReduction.ι R.U)).mp
  change (k ≫ AtlasReduction.redMap R.t) ≫ _ = _
  rw [Category.assoc, AtlasReduction.redMap_ι, ← Category.assoc, ke, Category.assoc, eq, ht]

/-- The whole intersection used in §6 is saturated, before taking any
smaller principal open and without assuming the squares are cartesian. -/
theorem saturated (l : B.R ⟶ R.R) (hs : l ≫ R.s = B.s ≫ f.hom)
    (ht : l ≫ R.t = B.t ≫ f.hom) : B.s ⁻¹ᵁ A.U = B.t ⁻¹ᵁ A.U := by
  obtain ⟨k,_,ks,kt⟩ := A.reduced_arrow l hs ht
  rw [A.good]
  ext z
  have h := smooth_invariant J.reduced (k z)
  rw [← Scheme.Hom.comp_apply,ks,← Scheme.Hom.comp_apply k,kt] at h
  exact and_congr (smooth_invariant I z) h

abbrev arrowOpen := (B.s ⁻¹ᵁ A.U) ⊓ (B.t ⁻¹ᵁ A.U)

/-- A single resolution of the arrow space comparing the two actual
endpoints on the same modification. No groupoid law upstairs is asserted. -/
structure Arrows (A : Part I J f hp) where
  dense : DenseRange A.arrowOpen.ι
  T : Resolution.Model (A.arrowOpen.ι ≫ B.s ≫ I.obj.π)
  d : T.Y ⟶ B.R
  u : T.Y ⟶ A.N.Y
  v : T.Y ⟶ A.N.Y
  resolves : T.Resolves A.arrowOpen.ι (B.s ≫ I.obj.π) d
  onto : Surjective d
  left : u ≫ A.q = d ≫ B.s
  right : v ≫ A.q = d ≫ B.t

theorem arrows [IsAffine B.U] : Nonempty (Arrows A) := by
  have : IsAffineHom B.p := inferInstance
  have := isAffine_of_isAffineHom (pullback.fst B.p B.p)
  have : IsAffine B.R := isAffine_of_isAffineHom (pullback.lift B.s B.t B.over)
  have : IsSFT (B.s ≫ I.obj.π) := I.arrFT
  have : IsQuasiProjective (B.s ≫ I.obj.π) := IsQuasiProjective.of_affine _
  obtain ⟨hd,T,d,u,v,hT,hs,hu,hv⟩ :=
    resolved_endpoints A.resolves A.resolves A.dense A.dense B.s B.t
  exact ⟨⟨hd,T,d,u,v,hT,hs,hu,hv⟩⟩

namespace Arrows
variable {A : Part I J f hp} (E : Arrows A)

theorem wu : E.u ≫ A.N.π = E.T.π := by
  rw [← A.resolves.over, ← Category.assoc E.u A.q, E.left, Category.assoc E.d B.s, E.resolves.over]

theorem wv : E.v ≫ A.N.π = E.T.π := by
  rw [← A.resolves.over, ← Category.assoc E.v A.q, E.right, Category.assoc E.d B.t]
  change E.d ≫ B.t ≫ I.base = _
  rw [← I.compat]
  exact E.resolves.over

theorem source_eq (z : E.T.π.An (Sp.pt (.id ℂ))) :
    A.q.an A.resolves.over (E.u.an E.wu z) = I.source (E.d.an E.resolves.over z) := by
  apply Subtype.ext
  change A.q.pt (E.u.pt z.val) = B.s.pt (E.d.pt z.val)
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, E.left]

theorem target_eq (z : E.T.π.An (Sp.pt (.id ℂ))) :
    A.q.an A.resolves.over (E.v.an E.wv z) = I.target (E.d.an E.resolves.over z) := by
  apply Subtype.ext
  change A.q.pt (E.v.pt z.val) = B.t.pt (E.d.pt z.val)
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, E.right]

/-- The preimages of the same dense set of good representatives meet
densely upstairs. No openness of either resolved endpoint is assumed. -/
theorem dense_both {G : Set (A.N.π.An (Sp.pt (.id ℂ)))} (go : IsOpen G) (hg : Dense G) (hw : G ⊆ A.W) :
    Dense ((E.u.an E.wu ⁻¹' G) ∩ (E.v.an E.wv ⁻¹' G)) := by
  have : IsSFT (B.s ≫ I.obj.π) := I.arrFT
  obtain ⟨_,_,_,sur,inj,_⟩ := analytic_resolution A.resolves (Sp.pt (.id ℂ)) A.dense
  obtain ⟨ho,_,hp,onto,hi,hd⟩ := analytic_resolution E.resolves (Sp.pt (.id ℂ)) E.dense
  let V := A.q.an A.resolves.over '' G
  have dv : Dense V := by
    apply dense_iff_inter_open.mpr
    intro O hO hn
    obtain ⟨x,hx,hg'⟩ := hg.inter_open_nonempty _ (hO.preimage (A.q.continuous_an A.resolves.over))
      (hn.preimage sur)
    exact ⟨_,hx,x,hg',rfl⟩
  have su : IsLocalHomeomorph I.source := HolIsoAt.isLocalHomeomorph I.src.holIsoAt_pt
  have tv : IsLocalHomeomorph I.target := HolIsoAt.isLocalHomeomorph I.tgt.holIsoAt_pt
  have dp {W : Set I.arr.ratPt} (h : Dense W) : Dense (E.d.an E.resolves.over ⁻¹' W) :=
    dense_above hp.continuous hp.isClosedMap onto ho hi hd h
  have eq₁ : E.d.an E.resolves.over ⁻¹' (I.source ⁻¹' V) ⊆ E.u.an E.wu ⁻¹' G := by
    rintro z ⟨x,hx,he⟩
    have e := he.trans (E.source_eq z).symm
    have hm : E.u.an E.wu z ∈ A.W := by
      unfold Part.W
      rw [mem_preimage,← e]
      exact hw hx
    rw [mem_preimage, ← inj (hw hx) hm e]
    exact hx
  have eq₂ : E.d.an E.resolves.over ⁻¹' (I.target ⁻¹' V) ⊆ E.v.an E.wv ⁻¹' G := by
    rintro z ⟨x,hx,he⟩
    have e := he.trans (E.target_eq z).symm
    have hm : E.v.an E.wv z ∈ A.W := by
      unfold Part.W
      rw [mem_preimage,← e]
      exact hw hx
    rw [mem_preimage, ← inj (hw hx) hm e]
    exact hx
  have du := (dp (dv.preimage su.isOpenMap)).mono eq₁
  have dt := (dp (dv.preimage tv.isOpenMap)).mono eq₂
  exact du.inter_of_isOpen_left dt (go.preimage (E.u.continuous_an E.wu))

/-- Both endpoints are compared in the original atlas, also over exceptional points. -/
theorem period_eq {H : Type*} {obs : J.obj.ratPt → H} (l : B.R ⟶ R.R)
    (hs : l ≫ R.s = B.s ≫ f.hom) (ht : l ≫ R.t = B.t ≫ f.hom)
    (ha : ∀ r, obs (J.source r) = obs (J.target r)) (z : E.T.π.An (Sp.pt (.id ℂ))) :
    obs (A.toAtlas (E.u.an E.wu z)) = obs (A.toAtlas (E.v.an E.wv z)) := by
  obtain ⟨r,er,et⟩ := arrows_of_squares I J f l hs ht (E.d.an E.resolves.over z)
  change obs (f.pt (A.q.an A.resolves.over (E.u.an E.wu z))) =
    obs (f.pt (A.q.an A.resolves.over (E.v.an E.wv z)))
  rw [E.source_eq,E.target_eq,← er,← et,ha]

/-- The transition uses one element of the prescribed countable group on
an entire connected open, even when the endpoint maps lose rank. -/
theorem transition [Countable Γ] (l : B.R ⟶ R.R)
    (hs : l ≫ R.s = B.s ≫ f.hom) (ht : l ≫ R.t = B.t ≫ f.hom)
    (ha : ∀ r, period (J.source r) = period (J.target r))
    {F G : A.N.π.An (Sp.pt (.id ℂ)) → D.Domain b}
    {U U' : Set (A.N.π.An (Sp.pt (.id ℂ)))}
    (hF : HorizontalInCharts (fun x ↦ (F x).val) U)
    (hG : HorizontalInCharts (fun x ↦ (G x).val) U')
    (projF : letI := D.domainAction b Γ hΓ
             ∀ x ∈ U, MulAction.orbit Γ (F x) = period (A.toAtlas x))
    (projG : letI := D.domainAction b Γ hΓ
             ∀ x ∈ U', MulAction.orbit Γ (G x) = period (A.toAtlas x))
    {O : Set (E.T.π.An (Sp.pt (.id ℂ)))} (ho : IsOpen O) (hc : _root_.IsConnected O)
    (hu : MapsTo (E.u.an E.wu) O U) (hv : MapsTo (E.v.an E.wv) O U') :
    letI := D.domainAction b Γ hΓ
    ∃ g : Γ, ∀ z ∈ O, F (E.u.an E.wu z) = g • G (E.v.an E.wv z) := by
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  have hf := horizontal_along E.u E.wu hF hu
  have hg := horizontal_along E.v E.wv hG hv
  have he : ∀ z ∈ O, MulAction.orbit Γ (F (E.u.an E.wu z)).val =
      MulAction.orbit Γ (G (E.v.an E.wv z)).val := by
    intro z hz
    rw [← Pure.forget_orbit D b Γ hΓ, ← Pure.forget_orbit D b Γ hΓ,
      projF _ (hu hz),projG _ (hv hz), E.period_eq l hs ht ha z]
  obtain ⟨g,hg'⟩ := Prescribed.overlap hm ho hc hf hg he
  exact ⟨g,fun z hz ↦ Subtype.ext (hg' hz)⟩

/-- The representatives are constructed near both endpoints. The equality
holds as maps throughout a connected open neighbourhood of the arrow. -/
def Matched (E : Arrows A) (D : Data W) (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V)
    (Γ : Subgroup (W ≃ₗ[ℝ] W)) (hΓ : Γ ≤ realIsometries D.Q)
    (period : J.obj.ratPt → Set (D.Domain b)) (z : E.T.π.An (Sp.pt (.id ℂ))) : Prop :=
  letI := D.domainAction b Γ hΓ
  ∃ (F : Representative D b Γ hΓ (period ∘ A.toAtlas) (E.u.an E.wu z))
    (G : Representative D b Γ hΓ (period ∘ A.toAtlas) (E.v.an E.wv z)),
    F.U ⊆ A.W ∧ G.U ⊆ A.W ∧ ∃ O, IsOpen O ∧ _root_.IsConnected O ∧ z ∈ O ∧
      MapsTo (E.u.an E.wu) O F.U ∧ MapsTo (E.v.an E.wv) O G.U ∧
      ∃ g : Γ, ∀ w ∈ O, F.F (E.u.an E.wu w) = g • G.F (E.v.an E.wv w)

theorem matched_at [Countable Γ] (l : B.R ⟶ R.R)
    (hs : l ≫ R.s = B.s ≫ f.hom) (ht : l ≫ R.t = B.t ≫ f.hom)
    (ha : ∀ r, period (J.source r) = period (J.target r)) (ho : IsOpen A.W)
    (z : E.T.π.An (Sp.pt (.id ℂ)))
    (hu : E.u.an E.wu z ∈ {y ∈ A.W | FullAt D b Γ hΓ (period ∘ A.toAtlas) y})
    (hv : E.v.an E.wv z ∈ {y ∈ A.W | FullAt D b Γ hΓ (period ∘ A.toAtlas) y}) :
    E.Matched D b Γ hΓ period z := by
  let := D.domainAction b Γ hΓ
  have := smooth_lpc E.T.π (Sp.pt (.id ℂ))
  obtain ⟨F,hF⟩ := hu.2.representative ho hu.1
  obtain ⟨G,hG⟩ := hv.2.representative ho hv.1
  let S := (E.u.an E.wu ⁻¹' F.U) ∩ (E.v.an E.wv ⁻¹' G.U)
  have op : IsOpen S := (F.op.preimage (E.u.continuous_an E.wu)).inter
    (G.op.preimage (E.v.continuous_an E.wv))
  have hm : z ∈ S := ⟨F.mem,G.mem⟩
  let O := pathComponentIn S z
  have hco : _root_.IsConnected O := (isPathConnected_pathComponentIn hm).isConnected
  have hu' : MapsTo (E.u.an E.wu) O F.U := fun _ h ↦ (pathComponentIn_subset h).1
  have hv' : MapsTo (E.v.an E.wv) O G.U := fun _ h ↦ (pathComponentIn_subset h).2
  exact ⟨F,G,hF,hG,O,op.pathComponentIn _,hco,mem_pathComponentIn_self hm,hu',hv',
    E.transition l hs ht ha F.hor G.hor F.proj G.proj (op.pathComponentIn _) hco hu' hv'⟩
end Arrows
end Part

namespace Comparison
variable {hr : L.Resolves i J.reduced.obj.π r} (C : Comparison J hr)

omit [IsOpenImmersion i] in
/-- On the arrow resolution one obtains a dense open with actual pairs
of horizontal representatives and a single transition on each connected
neighbourhood. The construction starts with the lift on the given model. -/
theorem matched_dense [Countable Γ] {f : I.obj ⟶ J.obj} [IsFinite f.hom]
    {A : Part I J f C.hp} (E : A.Arrows) (l : B.R ⟶ R.R)
    (hs : l ≫ R.s = B.s ≫ f.hom) (ht : l ≫ R.t = B.t ≫ f.hom)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ r, period (J.source r) = period (J.target r))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    Dense (interior {z | E.Matched D b Γ hΓ period z}) := by
  let G := interior {y ∈ A.W | FullAt D b Γ hΓ (period ∘ A.toAtlas) y}
  have hg : IsOpen G := isOpen_interior
  have dg : Dense G := C.part_rank A hf hl
  have op := (hg.preimage (E.u.continuous_an E.wu)).inter (hg.preimage (E.v.continuous_an E.wv))
  apply (E.dense_both hg dg (fun _ h ↦ (interior_subset h).1)).mono
  exact interior_maximal (fun z hz ↦ E.matched_at l hs ht ha (A.fibres hf).1 z
    (interior_subset hz.1) (interior_subset hz.2)) op
end Comparison

/-- Start with the *given* resolution on any dense open. The fixed model and
its comparison are shared by all finite positive parts. No horizontal lifts
on the fixed model, no fibre tests and no chosen charts are hypotheses. -/
theorem isolated_from_given [IsAffine R.U] (hr : L.Resolves i J.reduced.obj.π r)
    (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ∃ C : Comparison J hr, ∀ {B : Atlas (Sp ℂ)} (I : ComplexAtlas B) [IsAffine B.U],
      SaturatedConnected I → nnNormal B.U → 0 < topologicalKrullDim B.U →
      ∀ (f : I.obj ⟶ J.obj) [IsFinite f.hom], ∃ A : Part I J f C.hp,
        Nonempty (Part.Arrows A) ∧ IsOpen A.W ∧ Dense A.W ∧
        (∀ d, (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d}).Finite ∧
          _root_.IsDiscrete (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d})) ∧
        ∃ G : Set (A.N.π.An (Sp.pt (.id ℂ))), G.Nonempty ∧ IsOpen G ∧ Dense G ∧ G ⊆ A.W ∧
          ∀ y ∈ G, FullAt D b Γ hΓ (period ∘ A.toAtlas) y := by
  obtain ⟨C⟩ := compare_exists hr hi
  refine ⟨C,?_⟩
  intro B I _ hc hn hd f _
  obtain ⟨A⟩ := part_exists hc hn hd f C.hp dim
  obtain ⟨ho,dw,fin⟩ := A.fibres hf
  have : Nonempty I.obj.X := hc.1
  have := A.surj
  have : Nonempty A.N.Y := A.q.surjective.denseRange.nonempty
  have := IsQuasiProjective.locallyOfFiniteType A.N.π
  have : Nonempty (A.N.π.An (Sp.pt (.id ℂ))) := (A.N.π.denseRange_anSupport _).nonempty
  have den := C.part_rank A hf hl
  exact ⟨A,A.arrows,ho,dw,fin,_,den.nonempty,isOpen_interior,den,fun _ h ↦ (interior_subset h).1,
    fun _ h ↦ (interior_subset h).2⟩

section Nodes

/-- Split *all* isolated points off a node. Both restrictions are saturated
and are specified before choosing any comparison or period data. -/
structure Split (I : ComplexAtlas B) where
  zero : B.U.Opens
  mem : ∀ x, x ∈ zero ↔ IsOpen ({x} : Set B.U)
  fin : (zero : Set B.U).Finite
  closed : IsClosed (zero : Set B.U)
  satZero : B.s ⁻¹ᵁ zero = B.t ⁻¹ᵁ zero
  X : SchFT ℂ
  e : X ⟶ I.obj
  op : IsOpenImmersion e.hom
  cl : IsClosedImmersion e.hom
  positive : range e.hom = (zero : Set B.U)ᶜ
  sat : B.s ⁻¹' range e.hom = B.t ⁻¹' range e.hom

attribute [instance] Split.op Split.cl

theorem split_exists (I : ComplexAtlas B) : Nonempty (Split I) := by
  have : IsSFT I.obj.π := I.objFT
  have : JacobsonSpace B.U := LocallyOfFiniteType.jacobsonSpace I.obj.π
  have : IsLocallyNoetherian B.U := LocallyOfFiniteType.isLocallyNoetherian I.obj.π
  have : CompactSpace B.U := QuasiCompact.compactSpace_of_compactSpace I.obj.π
  have : AlgebraicGeometry.IsNoetherian B.U := {}
  let T := {y : B.U | IsOpen ({y} : Set B.U)}
  have ds : _root_.IsDiscrete T := isDiscrete_iff_forall_mem_exists_isOpen.mpr
    fun y hy ↦ ⟨{y},hy,inter_eq_self_of_subset_left (singleton_subset_iff.mpr hy)⟩
  have : DiscreteTopology T := isDiscrete_iff_discreteTopology.mp ds
  have : Finite T := finite_of_compact_of_discrete
  have cl : IsClopen T := by
    rw [← T.biUnion_of_singleton]
    exact ⟨T.toFinite.isClosed_biUnion fun _ h ↦
      isClosed_singleton_of_isLocallyClosed_singleton (IsOpen.isLocallyClosed h),
      isOpen_biUnion fun _ h ↦ h⟩
  have sat (z : B.R) : B.s z ∈ T ↔ B.t z ∈ T :=
    (open_point_iff B.s z).trans (open_point_iff B.t z).symm
  let U : B.U.Opens := ⟨Tᶜ,cl.compl.isOpen⟩
  let e := I.obj.openImm U
  have ho : IsOpenImmersion e.hom := inferInstanceAs (IsOpenImmersion U.ι)
  have hr : range e.hom = Tᶜ := U.range_ι
  have hc := IsClosedImmersion.of_isPreimmersion e.hom (hr.symm ▸ cl.compl.isClosed)
  refine ⟨⟨⟨T,cl.isOpen⟩,fun _ ↦ Iff.rfl,T.toFinite,cl.isClosed,?_,_,e,ho,hc,hr,?_⟩⟩
  · ext z
    exact sat z
  · rw [hr]
    exact Set.ext fun z ↦ not_congr (sat z)

namespace Split
variable (S : Split I)

abbrev atlas := RestrictedAtlas.atlas I S.e S.sat
abbrev complex := RestrictedAtlas.complex I S.e S.sat
abbrev inc : S.complex.obj ⟶ I.obj := S.e
abbrev arrow := RestrictedAtlas.map I S.e S.sat

theorem no_isolated (x : S.atlas.U) : ¬ IsOpen ({x} : Set S.atlas.U) := by
  intro h
  have hz : S.e.hom x ∈ S.zero := (S.mem _).mpr ((open_point_iff S.e.hom x).mpr h)
  exact (show S.e.hom x ∈ (S.zero : Set B.U)ᶜ by rw [← S.positive]; exact mem_range_self _) hz

theorem nonempty (hd : 0 < topologicalKrullDim B.U) : Nonempty S.atlas.U := by
  obtain ⟨x,hx⟩ := exists_positive_neighbourhood_point hd
  have h : x ∉ S.zero := fun h ↦
    (hx _ ((S.mem x).mp h) (mem_singleton x)).not_ge
      (topologicalKrullDim_zero_of_discreteTopology _)
  obtain ⟨z,_⟩ := (show x ∈ range S.e.hom by rw [S.positive]; exact h)
  exact ⟨z⟩

/-- Smoothness on the isolated summand follows from reduction. The identity
therefore suffices on this entire summand. -/
theorem zero_smooth [AlgebraicGeometry.IsReduced I.obj.X] : Smooth (S.zero.ι ≫ I.obj.π) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
  apply top_unique
  intro x _
  obtain ⟨y,hy,hs⟩ := I.obj.π.dense_smoothLocus_of_perfectField.inter_open_nonempty _
    ((S.mem x.val).mp x.property) (singleton_nonempty x.val)
  change x.val ∈ I.obj.π.smoothLocus
  rwa [← mem_singleton_iff.mp hy]

abbrev zeroObj := I.obj.openSub S.zero
abbrev zeroInc : S.zeroObj ⟶ I.obj := I.obj.openImm S.zero

theorem zero_finite : Finite S.zeroObj.ratPt := by
  have : Finite S.zeroObj.X := Set.finite_coe_iff.mpr S.fin
  exact Finite.of_injective _ S.zeroObj.support_injective

omit [IsOpenImmersion i] in
/-- On the zero summand density is pointwise existence. Even if this
summand maps entirely into the omitted locus of the given resolution,
the identity modification carries the prescribed horizontal lifts. -/
theorem zero_lifts [AlgebraicGeometry.IsReduced I.obj.X] (f : I.obj ⟶ J.obj) [IsFinite f.hom]
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    Pure.AfterResolution D b Γ hΓ (period ∘ (S.zeroInc ≫ f).pt) := by
  have : Smooth S.zeroObj.π := S.zero_smooth
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have := hr.projective
  have := IsProjective.isProper r
  have := surjective_of_resolves hr hi
  have := S.zero_finite
  have : DiscreteTopology S.zeroObj.ratPt := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    let σ : S.zeroObj.ratPt → S.zeroObj.X := S.zeroObj.π.anSupport (Sp.pt (.id ℂ))
    have he : σ ⁻¹' {σ x} = {x} := by
      ext y
      exact S.zeroObj.support_injective.eq_iff
    have hs : IsOpen ({σ x} : Set S.zeroObj.X) :=
      (open_point_iff S.zero.ι (σ x)).mp ((S.mem _).mp (σ x).property)
    rw [← he]
    exact hs.preimage (S.zeroObj.π.anSupport _).continuous
  obtain ⟨g,_,_,hg⟩ := factor_finite (I := I) (J := J) f
  let v := S.zeroInc ≫ g
  have eq : period ∘ (S.zeroInc ≫ f).pt = (period ∘ J.objPoints) ∘ v.hom.an v.over := by
    funext x
    exact congrArg period (hg (S.zeroInc.pt x)).symm
  rw [eq]
  have den := rank_on_test hr.over v.over hl isOpen_univ dense_univ
    (fun d ↦ (Set.toFinite _).isDiscrete)
  intro x
  obtain ⟨y,hy,h⟩ := den.inter_open_nonempty _ (isOpen_discrete {x}) (singleton_nonempty x)
  obtain rfl := mem_singleton_iff.mp hy
  obtain ⟨n,c,hc,F,hF,_⟩ := (interior_subset h).2
  exact ⟨n,c,hc,F,hF⟩

/-- The original arrow squares descend to the entire positive summand
with no new assumptions on the restricted arrow map. -/
theorem restrict_squares (f : I.obj ⟶ J.obj) (l : B.R ⟶ R.R)
    (hs : l ≫ R.s = B.s ≫ f.hom) (ht : l ≫ R.t = B.t ≫ f.hom) :
    (S.arrow ≫ l) ≫ R.s = S.atlas.s ≫ (S.inc ≫ f).hom ∧
    (S.arrow ≫ l) ≫ R.t = S.atlas.t ≫ (S.inc ≫ f).hom := by
  have us : S.arrow ≫ B.s = S.atlas.s ≫ S.e.hom := (RestrictedAtlas.source_isPullback I S.e S.sat).w
  have ut : S.arrow ≫ B.t = S.atlas.t ≫ S.e.hom := (RestrictedAtlas.target I S.e S.sat).w
  constructor
  · rw [Category.assoc,hs,← Category.assoc,us,Category.assoc]
    rfl
  · rw [Category.assoc,ht,← Category.assoc,ut,Category.assoc]
    rfl

/-- Every positive component meets the comparison open, without normality
or a choice of a minimal saturated component. -/
theorem positive_dense (g : S.complex.obj ⟶ J.reduced.obj) [IsFinite g.hom]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0) :
    Dense (g.hom ⁻¹' (J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)) := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : IsSFT S.complex.obj.π := S.complex.objFT
  have := LocallyOfFiniteType.jacobsonSpace J.reduced.obj.π
  have := LocallyOfFiniteType.jacobsonSpace S.complex.obj.π
  have := LocallyOfFiniteType.isLocallyNoetherian J.reduced.obj.π
  have := QuasiCompact.compactSpace_of_compactSpace J.reduced.obj.π
  have : AlgebraicGeometry.IsNoetherian J.reduced.obj.X := {}
  have fin := g.hom.finite_preimage (finite_singular_of_dim_le_zero J.reduced.obj.π dim)
  apply dense_iff_inter_open.mpr
  intro O ho hne
  by_contra hn
  have : JacobsonSpace O := JacobsonSpace.of_isOpenEmbedding ho.isOpenEmbedding_subtypeVal
  have fd : (closedPoints O).Finite := by
    rw [← ho.isOpenEmbedding_subtypeVal.preimage_closedPoints]
    apply (fin.preimage Subtype.val_injective.injOn).subset
    intro x hx
    exact ⟨g.hom.closePoints_subset_preimage_closedPoints hx,fun h ↦ hn ⟨x.val,x.property,h⟩⟩
  have := JacobsonSpace.discreteTopology fd
  obtain ⟨x,hx⟩ := hne
  apply S.no_isolated x
  simpa only [image_singleton] using ho.isOpenMap_subtype_val _ (isOpen_discrete ({⟨x,hx⟩} : Set O))

theorem modify [IsAffine R.U] [AlgebraicGeometry.IsReduced I.obj.X]
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} (hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p)
    (f : I.obj ⟶ J.obj) [IsFinite f.hom]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0) :
    ∃ A : Part S.complex J (S.inc ≫ f) hp, Nonempty A.Arrows := by
  have : IsAffine I.obj.X := isAffine_of_isAffineHom f.hom
  have : IsAffine S.atlas.U := isAffine_of_isAffineHom S.e.hom
  have : AlgebraicGeometry.IsReduced S.complex.obj.X := Smooth.isReduced S.e.hom
  have : IsSFT S.complex.obj.π := S.complex.objFT
  have : IsQuasiProjective S.complex.obj.π := IsQuasiProjective.of_affine _
  have : IsFinite (S.inc ≫ f).hom := inferInstanceAs (IsFinite (S.e.hom ≫ f.hom))
  obtain ⟨g,hg,hf,_⟩ := factor_finite (I := S.complex) (J := J) (S.inc ≫ f)
  let U := S.complex.obj.π.smoothLocus ⊓ g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus
  have hs : Smooth (U.ι ≫ S.complex.obj.π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property.1
  have hu : DenseRange U.ι := by
    rw [DenseRange,U.range_ι]
    exact S.complex.obj.π.dense_smoothLocus_of_perfectField.inter_of_isOpen_right
      (S.positive_dense g dim) (g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus).isOpen
  have sub (x) (hx : x ∈ U) : g.hom x ∈ range J.reduced.obj.π.smoothLocus.ι := by
    rw [J.reduced.obj.π.smoothLocus.range_ι]
    exact hx.2
  obtain ⟨N,q,b,hq,hq',eq,wb⟩ := resolve_over hp g.hom g.over U sub hs hu
  exact ⟨⟨g,hg,hf,U,rfl,hu,N,q,b,hq,hq',eq,wb⟩,Part.arrows _⟩
end Split
/-- The same fixed comparison for all reduced finite nodes. The two
endpoint squares suffice; no normality, affine presentation, connectedness
or positive dimension assumption on the node is required. On the positive
part the statements about representatives are deliberately dense-open. -/
theorem isolated_nodes [IsAffine R.U] [Countable Γ] (hr : L.Resolves i J.reduced.obj.π r)
    (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ r, period (J.source r) = period (J.target r))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ∃ C : Comparison J hr, ∀ {B : Atlas (Sp ℂ)} (I : ComplexAtlas B)
      [AlgebraicGeometry.IsReduced I.obj.X] (f : I.obj ⟶ J.obj) [IsFinite f.hom]
      (l : B.R ⟶ R.R), l ≫ R.s = B.s ≫ f.hom → l ≫ R.t = B.t ≫ f.hom →
      ∃ S : Split I, Pure.AfterResolution D b Γ hΓ (period ∘ (S.zeroInc ≫ f).pt) ∧
        ∃ (A : Part S.complex J (S.inc ≫ f) C.hp) (E : A.Arrows),
          S.atlas.s ⁻¹ᵁ A.U = S.atlas.t ⁻¹ᵁ A.U ∧
          (∀ d, (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d}).Finite ∧
            _root_.IsDiscrete (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d})) ∧
          Dense (interior {y ∈ A.W | FullAt D b Γ hΓ (period ∘ A.toAtlas) y}) ∧
          (0 < topologicalKrullDim B.U →
            ∃ y ∈ A.W, FullAt D b Γ hΓ (period ∘ A.toAtlas) y) ∧
          Dense (interior {z | E.Matched D b Γ hΓ period z}) := by
  obtain ⟨C⟩ := compare_exists hr hi
  refine ⟨C,?_⟩
  intro B I _ f _ l hs ht
  obtain ⟨S⟩ := split_exists I
  have : IsFinite (S.inc ≫ f).hom := inferInstanceAs (IsFinite (S.e.hom ≫ f.hom))
  obtain ⟨A,⟨E⟩⟩ := S.modify C.hp f dim
  obtain ⟨us,ut⟩ := S.restrict_squares f l hs ht
  have den := C.part_rank A hf hl
  refine ⟨S,S.zero_lifts f hr hi hl,A,E,A.saturated _ us ut,(A.fibres hf).2.2,den,?_,
    C.matched_dense E _ us ut hf ha hl⟩
  intro hd
  have : Nonempty S.complex.obj.X := S.nonempty hd
  have := A.surj
  have : Nonempty A.N.Y := A.q.surjective.denseRange.nonempty
  have := IsQuasiProjective.locallyOfFiniteType A.N.π
  have : Nonempty (A.N.π.An (Sp.pt (.id ℂ))) := (A.N.π.denseRange_anSupport _).nonempty
  obtain ⟨y,hy⟩ := den.nonempty
  exact ⟨y,(interior_subset hy).1,(interior_subset hy).2⟩

end Nodes
end Domain

#print axioms compare_exists
#print axioms Comparison.right_fibre
#print axioms Comparison.pure_common
#print axioms Part.pure
#print axioms rank_patch
#print axioms rank_on_test
#print axioms smooth_at_image
#print axioms Part.finite_branch
#print axioms Part.saturated
#print axioms Part.arrows
#print axioms Part.Arrows.dense_both
#print axioms Part.Arrows.period_eq
#print axioms Part.Arrows.transition
#print axioms Part.Arrows.matched_at
#print axioms Comparison.matched_dense
#print axioms isolated_from_given
#print axioms split_exists
#print axioms Split.zero_smooth
#print axioms Split.zero_finite
#print axioms Split.nonempty
#print axioms Split.zero_lifts
#print axioms Split.restrict_squares
#print axioms Split.modify
#print axioms isolated_nodes
end Positive.TheoremSix.Isolated
end
