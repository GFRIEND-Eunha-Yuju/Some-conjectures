import SixModifiedEnumeration
import WholeConnectedCurveLocal

/-!
# §6.1: the obstruction on a normal node, not on the whole atlas

The period is lifted on the modification, not assumed discrete there. Descend
at smooth centres by a projective section, and at contracted centres by scalar
removal. In particular a normal curve node works in an atlas of any dimension.
No positivity of the completion is implicit in constructing these local lifts.
For curves we also pass to the actual finite quotient: the remaining
classification problem concerns curves with no regular differential.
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
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix
namespace Isolated
open FibreNerve FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {period : J.obj.ratPt → Set (D.Domain b)}
    {hr : L.Resolves i J.reduced.obj.π r}

attribute [local instance] ImmersedPatch.laws ImmersedPatch.affine ImmersedPatch.finite
  ImmersedPatch.arr ImmersedPatch.immersed

local notation "s₀" => Sp.pt (RingHom.id ℂ)

section SmoothOpen
variable {X Y T : Scheme.{0}} {π : X ⟶ Sp ℂ} {ρ : Y ⟶ Sp ℂ}
    {M : Model V} {G : Type} [Group G] [Countable G] [MulAction G (Flag M)]

/-- A projective rational section suffices on *every* smooth open of the
base. Neither the section nor the smoothness has to extend to its complement. -/
theorem lifts_on_smooth_open [Smooth ρ] (p : Y ⟶ X) [IsProjective p] (wp : p ≫ π = ρ)
    (j : T ⟶ X) [IsOpenImmersion j] (hd : DenseRange j) (v : T ⟶ Y) (ev : v ≫ p = j)
    (U : X.Opens) [Smooth (U.ι ≫ π)] {obs : π.An s₀ → Set (Flag M)}
    (hm : Prescribed.Translates G M) (hl : Prescribed.Lifts G (obs ∘ p.an wp)) :
    Prescribed.Lifts G (obs ∘ U.ι.an (π' := π) rfl) := by
  let A := U.ι ⁻¹ᵁ j.opensRange
  have da : DenseRange A.ι := by
    rw [DenseRange,A.range_ι]
    exact (show Dense (range j) from hd).preimage U.ι.isOpenMap
  have sub : range (A.ι ≫ U.ι) ⊆ range j := by
    rintro _ ⟨z,rfl⟩
    exact z.property
  let k := IsOpenImmersion.lift j (A.ι ≫ U.ι) sub
  have ek : (k ≫ v) ≫ p = A.ι ≫ U.ι := by
    rw [Category.assoc,ev]
    exact IsOpenImmersion.lift_fac ..
  let a := pullback.fst p U.ι
  let t := pullback.snd p U.ι
  have e : a ≫ p = t ≫ U.ι := pullback.condition
  have w : t ≫ U.ι ≫ π = a ≫ ρ := by rw [← Category.assoc,← e,Category.assoc,wp]
  have comm : U.ι.an (s := s₀) (π' := π) rfl ∘ t.an w =
      p.an wp ∘ a.an (π' := ρ) rfl := by
    funext z
    apply Subtype.ext
    change U.ι.pt (t.pt z.val) = p.pt (a.pt z.val)
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,e]
  apply FibreModification.lifts_of_projective_section t w A.ι da
    (pullback.lift (k ≫ v) A.ι ek) (pullback.lift_snd ..) hm
  rw [Function.comp_assoc,comm,← Function.comp_assoc]
  exact Prescribed.Lifts.pull a rfl hl

omit [Countable G] in
/-- Use the inverse of the analytic open chart on an actual neighbourhood. -/
private theorem atFlag_of_open {obs : I.obj.ratPt → Set (Flag M)} (U : I.obj.X.Opens)
    (hl : Prescribed.Lifts G (obs ∘ U.ι.an (π' := I.obj.π) rfl))
    (x : I.obj.ratPt) (hx : x.val.support ∈ U) : AtFlag (I := I) G obs x := by
  have hr : x ∈ range (U.ι.an (π' := I.obj.π) rfl) := by
    rw [U.ι.range_an_support,U.range_ι]
    exact hx
  have : Nonempty ((U.ι ≫ I.obj.π).An s₀) := ⟨hr.choose⟩
  let c := U.ι.anOpenChart (s := s₀) (π' := I.obj.π) rfl
  have ht : x ∈ c.target := by unfold c; rw [U.ι.anOpenChart_target]; exact hr
  apply AtFlag.of_factor hl x c.symm (c.symm_regAt ht)
  filter_upwards [c.eventually_right_inv ht] with z hz
  exact congrArg obs hz
end SmoothOpen

namespace Part
variable {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {f : I.obj ⟶ J.obj} (A : Part I J f hp)
    {M : Model V} {G : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    {obs : I.obj.ratPt → Set (Flag M)}

/-- This includes smooth points mapping to singularities of the original atlas,
even when the modification contracts a positive-dimensional fibre there. -/
theorem atFlag_smooth (hm : Prescribed.Translates G M)
    (hl : Prescribed.Lifts G (obs ∘ A.q.an A.resolves.over)) (x : I.obj.ratPt)
    (hx : x.val.support ∈ I.obj.π.smoothLocus) : AtFlag (I := I) G obs x := by
  have : IsSFT I.obj.π := I.objFT
  have : LocallyOfFinitePresentation I.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : Smooth (I.obj.π.smoothLocus.ι ≫ I.obj.π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  have := A.resolves.projective
  exact atFlag_of_open (I := I) I.obj.π.smoothLocus
    (lifts_on_smooth_open A.q A.resolves.over A.U.ι A.dense A.N.j A.resolves.comm
      I.obj.π.smoothLocus hm hl) x hx

/-- Descend across a single exceptional fibre. The removal theorem concerns the
actual comparison open of the node, not a normality test on the atlas. -/
theorem atFlag_fibre [IsAffine B.U] (hn : nnNormal B.U) (x : I.obj.ratPt)
    (hl : Prescribed.ContinuesOn G (obs ∘ A.q.an A.resolves.over)
      (A.q.an A.resolves.over ⁻¹' {x})) : AtFlag (I := I) G obs x := by
  have : IsSFT I.obj.π := I.objFT
  have := A.resolves.projective
  have := IsProjective.isProper A.q
  have := A.surj
  have := IsQuasiProjective.isSeparated A.N.π
  obtain ⟨_,_,he,hrm⟩ := A.removal_of_normal hn
  obtain ⟨U,ho,hu,F,cont,proj,hor⟩ := Prescribed.ContinuesOn.descend_plots A.resolves.over
    (obs := obs) (S := {x}) (A.connected_of_normal hn) hl
  refine ⟨U,F,ho,hu (mem_singleton x),fun z hz ↦ ⟨?_,proj z hz⟩,hor⟩
  refine flag_hol_of_removable he (analytic_resolution A.resolves s₀ A.dense).2.1
    hrm ho cont ?_ hz
  intro n φ a hφ ha _
  apply flag_horizontal_hol (F := F ∘ φ)
  filter_upwards [hφ.eventually,hφ.continuousAt.eventually (ho.eventually_mem ha)] with w hw hw'
  exact hor φ w hw hw'

/-- Only the part of the fixed resolution seen by this node. -/
abbrev footprint (x : I.obj.ratPt) :=
  A.b.an A.overBase '' (A.q.an A.resolves.over ⁻¹' {x})

/-- The dimension bound is on the node alone. -/
theorem footprint_finite_of_curve (hd : topologicalKrullDim B.U ≤ 1) (x : I.obj.ratPt) :
    (A.footprint x).Finite := by
  have := finite_resolution_of_curve A.resolves hd
  have := IsQuasiProjective.isSeparated A.N.π
  have := IsQuasiProjective.locallyOfFiniteType A.N.π
  have : QuasiCompact A.N.π := IsQuasiProjective.quasiCompact
  have : IsSFT A.N.π := {}
  let Y : SchFT ℂ := ⟨A.N.Y,A.N.π⟩
  let g : Y ⟶ I.obj := ⟨A.q,A.resolves.over⟩
  have : IsFinite g.hom := ‹IsFinite A.q›
  have fin : (A.q.an A.resolves.over ⁻¹' {x}).Finite :=
    Set.finite_coe_iff.mp (g.finite_pointsFiber x)
  exact fin.image _

/-- The footprint need not be a fibre of `p`. It is locally path connected
because a compact projective fibre maps onto it by a closed quotient map. -/
theorem footprint_lpc (x : I.obj.ratPt) : LocallyPathConnectedSpace (A.footprint x) := by
  have : IsSFT I.obj.π := I.objFT
  have := A.resolves.projective
  have := IsProjective.isProper A.q
  have := IsQuasiProjective.isSeparated P.π
  let F := A.q.an A.resolves.over ⁻¹' {x}
  have hk : IsCompact F := (A.q.isProperMap_an A.resolves.over).isCompact_preimage isCompact_singleton
  have : CompactSpace F := isCompact_iff_compactSpace.mp hk
  have : LocallyPathConnectedSpace F := resolution_fibre_lpc A.q A.resolves.over x
  let u : F → A.footprint x := imageFactorization (A.b.an A.overBase) F
  have hu : Continuous u := ((A.b.continuous_an A.overBase).comp continuous_subtype_val).subtype_mk _
  have hc : IsClosedMap u := fun _ h ↦ (h.isCompact.image hu).isClosed
  exact (hc.isQuotientMap hu imageFactorization_surjective).locallyPathConnectedSpace

/-- A possible obstruction is simultaneously singular on both spaces, and
the modification must have infinite image in the fixed resolution. -/
def centres : Set I.obj.ratPt :=
  {x ∈ bad (I := I) J f | x.val.support ∉ I.obj.π.smoothLocus ∧ (A.footprint x).Infinite}

theorem centres_finite [IsFinite f.hom]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0) :
    A.centres.Finite := (bad_finite (I := I) f dim).subset fun _ hx ↦ hx.1

theorem centres_empty_of_curve (hd : topologicalKrullDim B.U ≤ 1) : A.centres = ∅ :=
  eq_empty_of_forall_notMem fun x h ↦ h.2.2 (A.footprint_finite_of_curve hd x)

/-- It suffices for loops to die in *either* ambient smooth space. In the
second case continue on the footprint, then pull a whole neighbourhood back.
Neither alternative is needed on a finite footprint. -/
theorem atFlag_on_node [IsAffine B.U] (hn : nnNormal B.U) {q : J.obj.ratPt → Set (Flag M)}
    (hm : Prescribed.Translates G M) (hl : Prescribed.Lifts G (q ∘ J.objPoints ∘ p.an hp.over))
    (x : I.obj.ratPt) (h : x ∈ A.centres →
      VanishingLoops (A.q.an A.resolves.over ⁻¹' {x}) ∨ VanishingLoops (A.footprint x)) :
    AtFlag (I := I) G (q ∘ f.pt) x := by
  have : IsSFT I.obj.π := I.objFT
  have := A.resolves.projective
  have := IsProjective.isProper A.q
  have := IsQuasiProjective.isSeparated P.π
  have := IsQuasiProjective.isSeparated A.N.π
  by_cases hx : x ∈ bad (I := I) J f
  · have up : Prescribed.Lifts G ((q ∘ f.pt) ∘ A.q.an A.resolves.over) := by
      change Prescribed.Lifts G (q ∘ A.toAtlas)
      rw [A.toAtlas_eq,← Function.comp_assoc]
      exact Prescribed.Lifts.pull A.b A.overBase hl
    by_cases sm : x.val.support ∈ I.obj.π.smoothLocus
    · exact A.atFlag_smooth hm up x sm
    apply A.atFlag_fibre hn x
    let F := A.q.an A.resolves.over ⁻¹' {x}
    have hk : IsCompact F :=
      (A.q.isProperMap_an A.resolves.over).isCompact_preimage isCompact_singleton
    have hc := A.connected_of_normal hn x
    have cb := A.b.continuous_an (s := s₀) A.overBase
    have ci : _root_.IsConnected (A.footprint x) := hc.image _ cb.continuousOn
    have pull (ht : Prescribed.ContinuesOn G (q ∘ J.objPoints ∘ p.an hp.over) (A.footprint x)) :
        Prescribed.ContinuesOn G ((q ∘ f.pt) ∘ A.q.an A.resolves.over) F := by
      change Prescribed.ContinuesOn G (q ∘ A.toAtlas) F
      rw [A.toAtlas_eq,← Function.comp_assoc]
      exact Prescribed.ContinuesOn.pull A.b A.overBase ht (fun _ hz ↦ mem_image_of_mem _ hz)
    by_cases fin : (A.footprint x).Finite
    · apply pull
      have := isDiscrete_iff_discreteTopology.mp fin.isDiscrete
      obtain ⟨a,ha⟩ := ci.nonempty
      have sub := ci.isPreconnected.subset_connectedComponentIn ha (Subset.refl (A.footprint x))
      rw [connectedComponentIn_eq_image ha,connectedComponent_eq_singleton,image_singleton] at sub
      obtain ⟨O,ho,ha',B,hB,proj⟩ := hl a
      exact ⟨O,ho,sub.trans (singleton_subset_iff.mpr ha'),B,hB,proj⟩
    rcases h ⟨hx,sm,fin⟩ with hv | hv
    · have := resolution_fibre_lpc A.q A.resolves.over x
      exact Prescribed.continue_fibre hm up hk hc hv
    · have := A.footprint_lpc x
      exact pull (Prescribed.continue_fibre hm hl (hk.image cb) ci hv)
  have hx' : J.objPoints.symm (f.pt x) ∈ locus J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π s₀ :=
    not_not.mp hx
  obtain ⟨d,hd,he⟩ := inverse_on_open hp s₀ _ hx'
  have hφ := (J.hol_objPoints_symm (f.pt x)).comp (f.regAt_pt x)
  apply AtFlag.of_factor hl x _ (hd.comp (f := J.objPoints.symm ∘ f.pt) hφ)
  filter_upwards [hφ.continuousAt.eventually he] with y hy
  change p.an hp.over (d (J.objPoints.symm (f.pt y))) = J.objPoints.symm (f.pt y) at hy
  simp only [Function.comp_apply,hy,Homeomorph.apply_symm_apply]
end Part

namespace Comparison
variable (C : Comparison J hr) [Countable Γ]

/-- The only remaining loop tests are on this node, not on every component of
an exceptional fibre of the given resolution. Finiteness is used downstairs. -/
theorem germs_on_node [IsAffine B.U] (hn : nnNormal B.U)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    {f : I.obj ⟶ J.obj} [IsFinite f.hom] (A : Part I J f C.hp)
    (l : B.R ⟶ R.R) (ls : l ≫ R.s = B.s ≫ f.hom) (lt : l ≫ R.t = B.t ≫ f.hom)
    (hz : ∀ x ∈ A.centres,
      VanishingLoops (A.q.an A.resolves.over ⁻¹' {x}) ∨ VanishingLoops (A.footprint x)) :
    letI := D.flagAction b Γ hΓ
    ∃ K : ∀ x : I.obj.ratPt, PathGeneration.LiftGerm (Flag (D.model b)) x,
      (∀ i z, MulAction.orbit Γ ((K i).val z) = Subtype.val '' period (f.pt z.val)) ∧
      I.GermOrbits Γ K ∧ ∀ x, (K x).BranchHorizontal := by
  let := D.flagAction b Γ hΓ
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  have ht := (C.transfer_pure hl).flags
  refine germs_of_flags (I := I) (G := Γ) ?_ ?_ (fun x ↦
    A.atFlag_on_node hn (q := fun y ↦ Subtype.val '' period y) hm ht x (hz x))
  · intro d
    refine ((hf (Subtype.val ⁻¹' d)).preimage' (f := f.pt)
      (fun y _ ↦ Set.finite_coe_iff.mp (f.finite_pointsFiber y))).subset ?_
    intro x hx
    change period (f.pt x) = Subtype.val ⁻¹' d
    change Subtype.val '' period (f.pt x) = d at hx
    rw [← hx, Set.preimage_image_eq _ Subtype.val_injective]
  · intro z
    obtain ⟨u,hu,hv⟩ := arrows_of_squares I J f l ls lt z
    simp only [Function.comp_apply, ← hu, ← hv, ha u]
end Comparison

open Positive.TransportAdapter PathGeneration.LocalSystem Q478.Twelve.PeriodFrames
attribute [local instance] discreteGL discreteGL_spec
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open Q478.Cover Q478.Cover.BoundaryInertia Positive.Whole.HypothesisCut
open Positive.Whole.ConnectedCurve Active.CurvePeriod
attribute [local instance] FinitePatch.inc FinitePatch.irr FinitePatch.sm
  WindowCompletion.inc WindowCompletion.sm
  WindowCompletion.proj WindowCompletion.integral SheetModel.smooth SheetModel.proj
  SheetModel.integral

section CurveNode
variable [IsAffine R.U] [Countable Γ]

/-- A curve node, possibly in a higher dimensional atlas with singular
normalization. There are no hypotheses on exceptional monodromy. -/
theorem germs_of_curve_node (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (P : ImmersedPatch J) (hd : topologicalKrullDim P.R.U ≤ 1) :
    letI := D.flagAction b Γ hΓ
    ∃ K : ∀ x : P.J.obj.ratPt, PathGeneration.LiftGerm (Flag (D.model b)) x,
      (∀ i z, MulAction.orbit Γ ((K i).val z) = Subtype.val '' period (P.f.pt z.val)) ∧
      P.J.GermOrbits Γ K ∧ ∀ x, (K x).BranchHorizontal := by
  obtain ⟨C⟩ := compare_exists hr hi
  obtain ⟨A⟩ := part_exists P.conn P.normal P.pos P.f C.hp dim
  apply C.germs_on_node P.normal hf ha hl A P.b P.source P.target.w
  rw [A.centres_empty_of_curve hd]
  simp

/-- Actual selected horizontal frame with the prescribed original orbits.
This claim does not involve a completion or assume log general type. -/
theorem frame_of_curve_node (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (P : ImmersedPatch J) (hd : topologicalKrullDim P.R.U ≤ 1) :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    ∃ (K : ∀ x : P.J.obj.ratPt, PathGeneration.LiftGerm (Flag (D.model b)) x)
      (F : SelectedFrame Γ W K (𝟙 P.J.obj) P.patch),
      ∀ x y, y ∈ F.A x → MulAction.orbit Γ (F.q x y) = Subtype.val '' period (P.f.pt y) := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  obtain ⟨K,eq,orb,hor⟩ := germs_of_curve_node hr hi dim hf ha hl P hd
  have : IsFinite (𝟙 P.J.obj : P.J.obj ⟶ P.J.obj).hom :=
    inferInstanceAs (IsFinite (𝟙 P.J.obj.X))
  obtain ⟨F⟩ := SelectedFrame.exists_of_comparison (G := Γ) (H := W)
    P.normal P.pos P.patch (𝟙 P.J.obj) (𝟙 P.R.R)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) orb
    (holAt_subgroupAction b D.Q (Complex.I ^ D.weight) (D.form b) Γ hΓ) hor
  refine ⟨K,F,fun x y hy ↦ ?_⟩
  rw [F.eq,Function.comp_apply,PathGeneration.LiftGerm.extend_eq _
    (y := (𝟙 P.J.obj : P.J.obj ⟶ P.J.obj).pt y) (F.sub x hy),eq]
  simp only [SFT.pt_id]

omit [IsAffine R.U] in
/-- Purity follows on the actual charts, not just on the open where one
started with the rational section. No lift family on the original atlas is used. -/
theorem compatible_of_orbits (P : ImmersedPatch J) :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    ∀ {K : ∀ x : P.J.obj.ratPt, PathGeneration.LiftGerm (Flag (D.model b)) x}
      (F : SelectedFrame Γ W K (𝟙 P.J.obj) P.patch),
      (∀ x y, y ∈ F.A x → MulAction.orbit Γ (F.q x y) = Subtype.val '' period (P.f.pt y)) →
      PureFrameGrading.Compatible b Γ F.A F.q := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  intro K F eq
  apply PureFrameTate.of_pure (hΓ := hΓ)
  intro x y hy
  have h : F.q x y ∈ Subtype.val '' period (P.f.pt y) := by
    rw [← eq x y hy]
    exact MulAction.mem_orbit_self _
  obtain ⟨v,_,e⟩ := h
  rw [← e]
  exact v.property

/-- The cover may be constructed over a prescribed completion at arbitrary
depth. Failure to obtain a general type target would exhibit a smooth
projective curve with no regular differential which is not a projective line.
In particular it rules out a nonconstant map on any open of the original
window to a smooth projective curve carrying a nonzero regular differential. -/
theorem curve_quotient_or_obstruction (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (P : ImmersedPatch J) (hd : topologicalKrullDim P.R.U ≤ 1)
    (Y : WindowCompletion P.patch.O) (l : ℕ) :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    ∃ (K : ∀ x : P.J.obj.ratPt, PathGeneration.LiftGerm (Flag (D.model b)) x)
      (F : SelectedFrame Γ W K (𝟙 P.J.obj) P.patch) (X : F.SectionModel l),
      X.W = Y ∧ (∀ x y, y ∈ F.A x →
        MulAction.orbit Γ (F.q x y) = Subtype.val '' period (P.f.pt y)) ∧
      PureFrameGrading.Compatible b Γ F.A F.q ∧ topologicalKrullDim X.T.B.Z.X = 1 ∧
      (QuotientTarget X.r ∨ (¬ Nonempty (X.T.B.Z ≅ projectiveLine) ∧
        ¬ OAI.NumberTheory.Vojta.Geometry.Eff (canonical X.T.B.Z.π) ∧
        ¬ OpenFormImage P.patch.O ∧
        degree (canonical X.T.B.Z.π) + (X.T.B.boundary.divisor.ncard : ℤ) ≤ 0)) := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  obtain ⟨K,F,eq⟩ := frame_of_curve_node hr hi dim hf ha hl P hd
  have hc := compatible_of_orbits (hΓ := hΓ) P F eq
  have dq := P.patch.curve_of_chart
    (P.patch.v.hom.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hd)
  obtain ⟨X,hw⟩ := section_model_over F Y l
  have dz := (X.curve_geometry dq).1
  refine ⟨K,F,X,hw,eq,hc,dz,or_iff_not_imp_left.mpr (fun bad ↦ ?_)⟩
  have ne : ¬ OAI.NumberTheory.Vojta.Geometry.Eff (canonical X.T.B.Z.π) :=
    fun h ↦ bad (target_of_low_shapes X hc dq (Differential.lowShapes_of_effective dz h))
  have dw := (Resolved.etale_dim X.W.j).symm.trans dq
  exact ⟨fun ⟨e⟩ ↦ bad (target_of_rational_sheet X hc dq e),ne,
    fun h ↦ ne (Differential.pull_effective X.T.B.μ X.T.B.point dz dw
      ((h.along_open X.W.j).effective dw)),log_bound_of_no_target X dq bad⟩
end CurveNode


section Projection
attribute [local instance] FinitePatch.Shrink.baseOpen LocalFormProjection.integral
  LocalFormProjection.sm LocalFormProjection.pr FinitePatch.onto FinitePatch.et

/-- One nonclosed image, at one point over the selected part, suffices. The
projection is only defined on a smooth chart of the original atlas. Its
invariance is tested there; it need not extend to the normalization. -/
theorem formImage_of_point (P : ImmersedPatch J) (dq : topologicalKrullDim P.patch.O.X ≤ 1)
    (y : P.patch.T.X) (F : LocalFormProjection J) (u : F.U.X)
    (hu : F.j.hom u = (P.patch.v ≫ P.f).hom y) (t : F.Y.X) (ht : t < F.g.hom u) :
    OpenFormImage P.patch.O := by
  obtain ⟨R,q,hq⟩ := F.on_patch P.f P.b P.source P.target.w P.patch y u hu t ht
  refine ⟨F.Y,F.integral,F.sm,F.pr,F.dim,F.form,R.patch.O,R.j,R.baseOpen,R.patch.irr,q,?_⟩
  obtain ⟨x,z,hxz⟩ := (positive_pair _).mp R.patch.pos
  have dx := R.j.hom.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dq
  have low : IsMin x := ((curve_order _).mp dx x).resolve_right (fun h ↦ hxz.not_ge (h hxz.le))
  by_contra! same
  have sub : range q.hom ⊆ {q.hom x} := by
    rintro _ ⟨a,rfl⟩
    exact same a x
  have le : F.g.hom u ≤ q.hom x := Scheme.le_iff_specializes.mpr
    (specializes_iff_mem_closure.mpr (closure_mono sub (q.hom.denseRange _)))
  obtain ⟨v,hv⟩ := specialization_up q (ht.trans_le le)
  exact hv.not_ge (low hv.le)

/-- Failure identifies a strict specialization on the original atlas. Even a
local invariant projection detecting its upper point would be enough. -/
theorem missed_projection (P : ImmersedPatch J) (dq : topologicalKrullDim P.patch.O.X ≤ 1)
    (bad : ¬ OpenFormImage P.patch.O) :
    ∃ x y : J.obj.X, x < y ∧ ∀ (F : LocalFormProjection J) (u : F.U.X),
      F.j.hom u = y → IsMin (F.g.hom u) := by
  obtain ⟨a,b,hab⟩ := (positive_pair _).mp P.patch.pos
  obtain ⟨x,rfl⟩ := P.patch.g.hom.surjective a
  obtain ⟨y,hxy,rfl⟩ := Flat.generalizingMap P.patch.g.hom (Scheme.le_iff_specializes.mp hab.le)
  have h : x < y := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxy)
    (fun e ↦ hab.not_ge (P.patch.g.hom.continuous.specialization_monotone e))
  refine ⟨_,_,(P.patch.v ≫ P.f).hom.strictMono_of_locallyQuasiFinite h,?_⟩
  intro F u hu t ht
  exact by_contra fun hn ↦ bad (formImage_of_point P dq y F u hu t (lt_of_le_not_ge ht hn))
end Projection

#print axioms lifts_on_smooth_open
#print axioms Part.atFlag_smooth
#print axioms Part.atFlag_fibre
#print axioms Part.footprint_lpc
#print axioms Part.centres_finite
#print axioms Part.centres_empty_of_curve
#print axioms Part.atFlag_on_node
#print axioms Comparison.germs_on_node
#print axioms germs_of_curve_node
#print axioms frame_of_curve_node
#print axioms compatible_of_orbits
#print axioms curve_quotient_or_obstruction
#print axioms formImage_of_point
#print axioms missed_projection
end Isolated
end Positive.TheoremSix

namespace Positive.Whole.NormalModification
open Positive.TheoremSix Positive.TheoremSix.Isolated
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open Positive.Whole.ConnectedCurve Active.CurvePeriod Positive.Whole.HypothesisCut
open Positive.TransportAdapter PathGeneration.LocalSystem Q478.Twelve.PeriodFrames
open Q478.Cover Q478.Cover.BoundaryInertia
open scoped TensorProduct
attribute [local instance] NormalModification.qc discreteGL discreteGL_spec
  SheetModel.smooth SheetModel.proj SheetModel.integral
variable {S Z : Scheme.{0}} {D : Atlas S} {a : Z ⟶ D.U} {π : Z ⟶ Sp ℂ} {b : Sp ℂ ⟶ S}
  (A : AtlasAction D a π) [IsAffine Z] [GroupoidLaws D] (e : π ≫ b = a ≫ D.p)
  [LocallyOfFiniteType π] {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} (P : RelativeScalarAtlas D b J)
  {U₀ : Scheme.{0}} {i : U₀ ⟶ J.reduced.obj.X} [IsOpenImmersion i]
  {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
  {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries H.Q}
  {period : J.obj.ratPt → Set (H.Domain β)} [Countable Γ] [IsAffine R.U]

/-- Start at a reduced closed curve node, not at a supplied window or a model
of general type. Failure of the whole-cover construction forces a genus-zero
non-line and precludes form images on *every* admissible quotient chart. -/
theorem curve_window_or_obstruction [IsClosedImmersion (pullback.lift π a e)]
    [AlgebraicGeometry.IsReduced Z] (dz : topologicalKrullDim Z = 1)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ∃ N : NormalModification A, N.O = π.smoothLocus ∧
      (ComplexWindow N.action (N.O.ι.fromNormalization ⁻¹ᵁ N.O) ∨
        ((∀ C : N.IsolatedChart e P, ¬ OpenFormImage C.Q.O) ∧
          ∃ (T : SchFT ℂ) (_ : AlgebraicGeometry.IsIntegral T.X) (_ : Smooth T.π)
            (_ : IsProjective T.π), topologicalKrullDim T.X = 1 ∧ hd T.π (canonical T.π) = 0 ∧
            degree (canonical T.π) ≤ 0 ∧ ¬ Nonempty (T ≅ projectiveLine))) := by
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨N,hN⟩ := A.normal_modification
  obtain ⟨C₀⟩ := N.exists_isolatedChart e P (by rw [dz]; exact zero_lt_one)
  refine ⟨N,hN,or_iff_not_imp_left.mpr (fun bad ↦ ?_)⟩
  let := H.flagAction β Γ hΓ
  let := finiteDimensional_real β
  have := N.finite
  suffices fail : ∀ C : N.IsolatedChart e P, ¬ OpenFormImage C.Q.O ∧
      ∃ (T : SchFT ℂ) (_ : AlgebraicGeometry.IsIntegral T.X) (_ : Smooth T.π)
        (_ : IsProjective T.π), topologicalKrullDim T.X = 1 ∧ hd T.π (canonical T.π) = 0 ∧
        degree (canonical T.π) ≤ 0 ∧ ¬ Nonempty (T ≅ projectiveLine) from
    ⟨fun C ↦ (fail C).1,(fail C₀).2⟩
  intro C
  have dc : topologicalKrullDim C.immersed.R.U ≤ 1 :=
    C.C.e.hom.dim_le_of_locallyQuasiFinite.trans
      (N.O.ι.fromNormalization.dim_le_of_locallyQuasiFinite.trans dz.le)
  obtain ⟨Y⟩ := C.Q.exists_windowCompletion
  obtain ⟨K,F,X,_,_,_,dx,hq⟩ := curve_quotient_or_obstruction hr hi dim hf ha hl C.immersed dc Y 0
  rcases hq with target | ⟨np,ne,nb,bound⟩
  · exact (bad (window_of_quotient N e C.C C.Q X.r target)).elim
  · exact ⟨nb,_,X.T.B.integral,X.T.B.smooth,X.T.B.proj,dx,
      le_antisymm (le_of_not_gt (mt (eff_iff_hd _).mpr ne)) (hd_nonneg _ _),
      (le_add_of_nonneg_right (Int.natCast_nonneg _)).trans bound,np⟩

#print axioms curve_window_or_obstruction
end Positive.Whole.NormalModification

namespace Positive.Whole
open NumberField Positive.TheoremSix Positive.TheoremSix.Isolated
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open ConnectedCurve Active.CurvePeriod
open scoped TensorProduct
attribute [local instance] NormalModification.qc
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D] [IsAffineHom D.p]
  [LocallyOfFiniteType D.p] {K : IntermediateField ℚ ℂ} [NumberField K] {b : Sp K ⟶ S}
  (ρ : K →+* ℂ) {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} [IsAffine R.U]
  (P : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
  {U₀ : Scheme.{0}} {i : U₀ ⟶ J.reduced.obj.X} [IsOpenImmersion i]
  {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
  {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries H.Q}
  {period : J.obj.ratPt → Set (H.Domain β)} [Countable Γ]

include ρ P in
/-- At a single complex place, either all the actual arithmetic nodes admit
complex windows on their whole modifications, or the failure produces both
a missed point on the original atlas and a genus-zero non-line. No smooth
normalization, lift on the original atlas or general type theorem is assumed. -/
theorem curve_patches_or_obstruction (d : topologicalKrullDim R.U ≤ 1)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ c, (period ⁻¹' {c}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ComplexPatches D b ∨
      ((∃ x y : J.obj.X, x < y ∧ ∀ (F : LocalFormProjection J) (u : F.U.X),
          F.j.hom u = y → IsMin (F.g.hom u)) ∧
        ∃ (T : SchFT ℂ) (_ : AlgebraicGeometry.IsIntegral T.X) (_ : Smooth T.π)
          (_ : IsProjective T.π), topologicalKrullDim T.X = 1 ∧ hd T.π (canonical T.π) = 0 ∧
          degree (canonical T.π) ≤ 0 ∧ ¬ Nonempty (T ≅ projectiveLine)) := by
  refine or_iff_not_imp_right.mpr fun hn ↦ ?_
  intro Z z α e hc hz pos _ _ _ A M hm _
  let v := pullback.fst z (Sp.map ρ)
  let y := pullback.snd z (Sp.map ρ)
  have sq := IsPullback.of_hasPullback z (Sp.map ρ)
  obtain ⟨hy,ht,_⟩ := node_affine_finiteType_baseChange e sq
  have := node_isReduced_baseChange e sq
  have ec : y ≫ Sp.map ρ ≫ b = (v ≫ α) ≫ D.p := by
    rw [← Category.assoc,← sq.w,Category.assoc,e,Category.assoc]
  have := node_relative_closed_baseChange e sq ec
  have dp := positive_field_pullback sq pos
  let k := pullback.lift y (v ≫ α) ec ≫ P.base.isoPullback.inv
  have dz := le_antisymm (k.dim_le_of_locallyQuasiFinite.trans d)
    ((WithBot.one_le_iff_pos _).mpr dp)
  obtain ⟨N,hN,win⟩ := NormalModification.curve_window_or_obstruction (A.baseChange sq) ec P
    dz hr hi (isolated_of_curve J d) hf ha hl
  apply M.complex_of_place sq N hm hN
  rcases win with ok | ⟨fail,obs⟩
  · exact ok
  · obtain ⟨C⟩ := N.exists_isolatedChart ec P dp
    exact (hn ⟨missed_projection C.immersed (N.curve_patch ec C.C C.Q C.inside dz).le
      (fail C),obs⟩).elim

include ρ P in
/-- Local invariant projections into curves with a regular differential
suffice. In particular no positivity of any log canonical divisor is input. -/
theorem curve_patches_of_local_forms (d : topologicalKrullDim R.U ≤ 1)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ c, (period ⁻¹' {c}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (forms : LocalFormSeparates J) : ComplexPatches D b := by
  rcases curve_patches_or_obstruction ρ P d hr hi hf ha hl with ok | ⟨⟨x,y,hxy,miss⟩,_⟩
  · exact ok
  · obtain ⟨F,u,hu,t,ht⟩ := forms hxy
    exact (ht.not_ge (miss F u hu ht.le)).elim

#print axioms curve_patches_or_obstruction
#print axioms curve_patches_of_local_forms
end Positive.Whole
end
