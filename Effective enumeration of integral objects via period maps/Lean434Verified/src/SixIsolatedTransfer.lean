import CurveModification
import SixSliceEvaluation
import SixFibreModification
import SixContinuationReduction

/-!
# §6. Transfer to the actual affine normal nodes

Use the smooth open of the modification, rather than the regular locus with
an extra finite set removed. The algebraic normality of an `ImmersedPatch`
suffices on this very open. No projection in the coordinates of `NormalTest`
is constructed or needed. Continuation and logarithmic positivity are separate
issues from scalar removal.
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

namespace Part
variable {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {f : I.obj ⟶ J.obj} (A : Part I J f hp) [IsAffine B.U]

/-- Scalar removal across the entire complement of the comparison open.
This does not use isolation of the singularities or finiteness of `bad`. -/
theorem removal_of_normal (hn : nnNormal B.U) :
    ∃ (m : ℕ) (e : I.obj.ratPt → Cn m),
      Ambient e (locus A.U.ι I.obj.π (Sp.pt (.id ℂ))) ∧
      ScalarRemovable e (locus A.U.ι I.obj.π (Sp.pt (.id ℂ))) := by
  refine SliceEvaluation.removal I ?_ A.dense hn
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
  have sub : A.U ≤ I.obj.π.smoothLocus := A.good.le.trans inf_le_left
  exact top_unique fun x _ ↦ sub x.property

/-- In particular this is the *whole* analytic fibre, even over the
singularities of the normalized node. No continuation hypothesis enters. -/
theorem connected_of_normal (hn : nnNormal B.U) (x : I.obj.ratPt) :
    _root_.IsConnected (A.q.an A.resolves.over ⁻¹' {x}) := by
  have : IsSFT I.obj.π := I.objFT
  obtain ⟨_,_,he,hrm⟩ := A.removal_of_normal hn
  exact resolution_connected A.resolves A.dense he.embed.continuous hrm x
end Part

namespace Comparison
variable (C : Comparison J hr) [Countable Γ]

/-- Once a part has been constructed, no isolation or finiteness bound is
needed for the analytic descent. Good centres factor through the smooth
model. At all other centres use removal on the actual open of `A`. -/
theorem atFlag_normalPart [IsAffine B.U] (hn : nnNormal B.U) (hi : DenseRange i)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (hs : ContinuesOff hr hΓ period) {f : I.obj ⟶ J.obj} (A : Part I J f C.hp)
    (x : I.obj.ratPt) :
    letI := D.flagAction b Γ hΓ
    AtFlag (I := I) Γ (fun y ↦ Subtype.val '' period (f.pt y)) x := by
  let := D.flagAction b Γ hΓ
  by_cases hx : x ∈ bad (I := I) J f
  · obtain ⟨_,_,he,hrm⟩ := A.removal_of_normal hn
    exact C.at_bad_of_continuation hi hs A he hrm x hx
  have hx' : J.objPoints.symm (f.pt x) ∈ locus J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π
      (Sp.pt (.id ℂ)) := not_not.mp hx
  obtain ⟨d,hd,he⟩ := inverse_on_open C.hp (Sp.pt (.id ℂ)) _ hx'
  have hφ := (J.hol_objPoints_symm (f.pt x)).comp (f.regAt_pt x)
  apply AtFlag.of_factor (C.transfer_flags_of_continuation hl hs) x _
    (hd.comp (f := J.objPoints.symm ∘ f.pt) hφ)
  filter_upwards [hφ.continuousAt.eventually he] with y hy
  change C.p.an C.hp.over (d (J.objPoints.symm (f.pt y))) = J.objPoints.symm (f.pt y) at hy
  simp only [Function.comp_apply,hy,Homeomorph.apply_symm_apply]

/-- The arrow squares and finiteness are used only in passing from local
flags to discrete germs. No immersed chart or pullback square is required. -/
theorem germs_normalPart [IsAffine B.U] (hn : nnNormal B.U) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (hs : ContinuesOff hr hΓ period) {f : I.obj ⟶ J.obj} [IsFinite f.hom] (A : Part I J f C.hp)
    (l : B.R ⟶ R.R) (ls : l ≫ R.s = B.s ≫ f.hom) (lt : l ≫ R.t = B.t ≫ f.hom) :
    letI := D.flagAction b Γ hΓ
    ∃ K : ∀ x : I.obj.ratPt, PathGeneration.LiftGerm (Flag (D.model b)) x,
      (∀ i z, MulAction.orbit Γ ((K i).val z) = Subtype.val '' period (f.pt z.val)) ∧
      I.GermOrbits Γ K ∧ ∀ x, (K x).BranchHorizontal := by
  let := D.flagAction b Γ hΓ
  refine germs_of_flags (I := I) (G := Γ) ?_ ?_ (C.atFlag_normalPart hn hi hl hs A)
  · intro d
    refine ((hf (Subtype.val ⁻¹' d)).preimage' (f := f.pt)
      (fun y _ ↦ Set.finite_coe_iff.mp (f.finite_pointsFiber y))).subset ?_
    intro x hx
    change period (f.pt x) = Subtype.val ⁻¹' d
    change Subtype.val '' period (f.pt x) = d at hx
    rw [← hx, Set.preimage_image_eq _ Subtype.val_injective]
  · intro z
    obtain ⟨u,hu,hv⟩ := arrows_of_squares I J f l ls lt z
    rw [← hu, ← hv, ha u]
end Comparison

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Positive.TransportAdapter PathGeneration.LocalSystem Q478.Twelve.PeriodFrames
open Q478.Cover Q478.Cover.BoundaryInertia Active.LogPullback
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.inc
  WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj

namespace ContinuationData
variable [Countable Γ] [IsAffine R.U] (h : ContinuationData J hr hΓ period) (P : ImmersedPatch J)

include h in
/-- Isolation is now used only to produce the algebraic modification. -/
theorem normalizedGerms :
    letI := D.flagAction b Γ hΓ
    ∃ K : ∀ x : P.J.obj.ratPt, PathGeneration.LiftGerm (Flag (D.model b)) x,
      (∀ i z, MulAction.orbit Γ ((K i).val z) = Subtype.val '' period (P.f.pt z.val)) ∧
      P.J.GermOrbits Γ K ∧ ∀ x, (K x).BranchHorizontal := by
  obtain ⟨A⟩ := part_exists P.conn P.normal P.pos P.f h.comparison.hp h.dim
  exact h.comparison.germs_normalPart P.normal h.dense h.finite h.arrows h.lift h.continues
    A P.b P.source P.target.w

/-- Use the same choice predicate as `ContinuationData.frame`, but make the
frame available without any external analytic normality test. -/
def normalizedFrame :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    SelectedFrame Γ W (h.normalizedGerms P).choose (𝟙 P.J.obj) P.patch := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  have : IsFinite (𝟙 P.J.obj : P.J.obj ⟶ P.J.obj).hom :=
    inferInstanceAs (IsFinite (𝟙 P.J.obj.X))
  exact Classical.choice (SelectedFrame.exists_of_comparison (G := Γ) (H := W)
    P.normal P.pos P.patch (𝟙 P.J.obj) (𝟙 P.R.R)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    (h.normalizedGerms P).choose_spec.2.1
    (holAt_subgroupAction b D.Q (Complex.I ^ D.weight) (D.form b) Γ hΓ)
    (h.normalizedGerms P).choose_spec.2.2)

/-- Positivity is tested on the original period orbits on every chart. -/
theorem normalizedFrame_period :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    let F := h.normalizedFrame P
    ∀ x y, y ∈ F.A x → MulAction.orbit Γ (F.q x y) = Subtype.val '' period (P.f.pt y) := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  intro F x y hy
  rw [F.eq, Function.comp_apply, PathGeneration.LiftGerm.extend_eq _
    (y := (𝟙 P.J.obj : P.J.obj ⟶ P.J.obj).pt y) (F.sub x hy),
    (h.normalizedGerms P).choose_spec.1]
  simp only [SFT.pt_id]

/-- End at the existing normalization interface. Only one completion for
this particular patch is needed; no `Test P` or scalar removal argument. -/
theorem ready_of_normalizedFrame
    (big : letI := D.flagAction b Γ hΓ
           letI := finiteDimensional_real b
           ∃ Y : WindowCompletion P.patch.O,
             Big (logCanonical Y.T.π ((h.normalizedFrame P).maxBoundary Y.tori))) :
    WindowReady P := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  obtain ⟨Y,hy⟩ := big
  let F := h.normalizedFrame P
  exact .mk F (F.singleModel_of_maxBoundary Y.tori Y.dense hy).sections
end ContinuationData

/-! ## Finite exceptional fibres, including arbitrary curve resolutions -/

section Curves
variable {X U : Scheme.{0}} {K : Type} [Field K] {u : U ⟶ Sp K}
    {j : U ⟶ X} [IsOpenImmersion j] {π : X ⟶ Sp K} {M : Resolution.Model u}
    {p : M.Y ⟶ X}

/-- No pure dimension or irreducibility hypothesis: each smooth relative
rank occurring on the model already occurs on the common open. -/
theorem model_dim_le (M : Resolution.Model u) :
    topologicalKrullDim M.Y ≤ topologicalKrullDim U := by
  rw [M.π.dim_eq_iSup_rdim]
  refine iSup_le fun y ↦ ?_
  obtain ⟨_,he,z,rfl⟩ := (show Dense (range M.j) from M.dense).inter_open_nonempty _
    (M.π.isLocallyConstant_rdim.isOpen_fiber (M.π.rdim y)) ⟨y,rfl⟩
  have h : (M.j ≫ M.π).rdim z = M.π.rdim y := by
    rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add]
    exact he
  rw [← h]
  exact ((M.j ≫ M.π).smoothAt z).rdim_le

/-- A projective resolution of a curve is finite. The dimension bound is
on the target, not on the resolution, and the target need not be normal. -/
theorem finite_resolution_of_curve (hp : M.Resolves j π p)
    (hd : topologicalKrullDim X ≤ 1) : IsFinite p := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.locallyOfFiniteType M.π
  have : QuasiCompact M.π := IsQuasiProjective.quasiCompact
  have := LocallyOfFiniteType.isLocallyNoetherian M.π
  have := QuasiCompact.compactSpace_of_compactSpace M.π
  have : AlgebraicGeometry.IsNoetherian M.Y := {}
  have : LocallyQuasiFinite j :=
    Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified j
  have fin := Modification.finite_complement
    ((model_dim_le M).trans (j.dim_le_of_locallyQuasiFinite.trans hd))
    M.j.isOpenEmbedding.isOpen_range M.dense
  have : LocallyQuasiFinite p := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro x
    by_cases hx : x ∈ range j
    · suffices (p ⁻¹' {x}).Subsingleton from this.finite
      have lift (y : M.Y) (hy : y ∈ p ⁻¹' {x}) : y ∈ range M.j := by
        rw [← hp.preimage, mem_preimage, show p y = x from hy]
        exact hx
      intro y hy z hz
      obtain ⟨a,rfl⟩ := lift y hy
      obtain ⟨c,rfl⟩ := lift z hz
      apply congrArg M.j
      apply j.isOpenEmbedding.injective
      rw [← hp.comm, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact (show p (M.j a) = x from hy).trans (show p (M.j c) = x from hz).symm
    · refine fin.subset fun y hy ↦ ?_
      rw [← hp.preimage, mem_compl_iff, mem_preimage, show p y = x from hy]
      exact hx
  exact IsFinite.of_isProper_of_locallyQuasiFinite p
end Curves

/-- The isolation bound also follows from the curve bound. Use the Jacobson
property of the closed complement, not discreteness of arbitrary finite T₀ spaces. -/
theorem isolated_of_curve (J : ComplexAtlas R) (hd : topologicalKrullDim R.U ≤ 1) :
    topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0 := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have := J.reduced_obj_isReduced
  have := LocallyOfFiniteType.jacobsonSpace J.reduced.obj.π
  have := LocallyOfFiniteType.isLocallyNoetherian J.reduced.obj.π
  have := QuasiCompact.compactSpace_of_compactSpace J.reduced.obj.π
  have : AlgebraicGeometry.IsNoetherian J.reduced.obj.X := {}
  have h : topologicalKrullDim J.reduced.obj.X ≤ 1 :=
    (AtlasReduction.ι R.U).dim_le_of_locallyQuasiFinite.trans hd
  let S := (J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ
  have hf : S.Finite := Modification.finite_complement h J.reduced.obj.π.smoothLocus.isOpen
    J.reduced.obj.π.dense_smoothLocus_of_perfectField
  have : JacobsonSpace S := JacobsonSpace.of_isClosedEmbedding
    J.reduced.obj.π.smoothLocus.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal
  have : Finite S := hf.to_subtype
  have := JacobsonSpace.discreteTopology (closedPoints S).toFinite
  exact topologicalKrullDim_zero_of_discreteTopology S

omit [IsOpenImmersion i] in
/-- Separate the branches of a finite resolution: each *component* of the
analytic fibre is a singleton, though the fibre itself need not be one. -/
theorem continuesOff_of_finite [IsFinite r]
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ContinuesOff hr hΓ period := by
  let := D.flagAction b Γ hΓ
  have := IsQuasiProjective.isSeparated L.π
  have := IsQuasiProjective.locallyOfFiniteType L.π
  have : QuasiCompact L.π := IsQuasiProjective.quasiCompact
  have : IsSFT L.π := {}
  let Y : SchFT ℂ := ⟨L.Y,L.π⟩
  let g : Y ⟶ J.reduced.obj := ⟨r,hr.over⟩
  have : IsFinite g.hom := ‹IsFinite r›
  intro x _ y hy
  have hf : (r.an hr.over ⁻¹' {x}).Finite := Set.finite_coe_iff.mp (g.finite_pointsFiber x)
  have := isDiscrete_iff_discreteTopology.mp hf.isDiscrete
  rw [connectedComponentIn_eq_image hy, connectedComponent_eq_singleton, image_singleton]
  obtain ⟨O,ho,hy',B,hh,hq⟩ := hl.flags y
  exact ⟨O,ho,singleton_subset_iff.mpr hy',B,hh,hq⟩

/-- On curves the original resolution data suffice: no `StableOff`,
`ContinuesOff`, isolation test or assumption on the resolution fibres. -/
theorem continuation_of_curve (hr : L.Resolves i J.reduced.obj.π r)
    (hd : topologicalKrullDim R.U ≤ 1) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ u, period (J.source u) = period (J.target u))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ContinuationData J hr hΓ period := by
  have : topologicalKrullDim J.reduced.obj.X ≤ 1 :=
    (AtlasReduction.ι R.U).dim_le_of_locallyQuasiFinite.trans hd
  have := finite_resolution_of_curve hr this
  exact ⟨hi,isolated_of_curve J hd,hf,ha,hl,continuesOff_of_finite hl⟩

/-! ## Towers over a finite model of the branches -/

open private pointFibre from ResolutionLoops
open FibreModification

section Towers
variable [Countable Γ]
local notation "s₀" => Sp.pt (RingHom.id ℂ)

/-- The connected preimage of a component can meet only one branch of a
finite model. Use vanishing of loops of its *entire* tower fibre, rather
than making any assertion on the fundamental group of a subset of it. -/
private theorem continue_over_tower {X : SchFT ℂ} {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ}
    [Smooth ρ] [IsSeparated ρ] (ν : X ⟶ J.reduced.obj) [IsFinite ν.hom]
    {t : Y ⟶ X.X} (ht : Tower t) (wt : t ≫ X.π = ρ)
    {obs : ρ.An s₀ → Set (D.Domain b)}
    (hl : letI := D.flagAction b Γ hΓ
          Prescribed.Lifts Γ (fun z ↦ Subtype.val '' obs z))
    {x : J.reduced.obj.ratPt} {S : Set (ρ.An s₀)} (hc : _root_.IsConnected S)
    (sub : t.an wt '' S ⊆ ν.pt ⁻¹' {x}) :
    letI := D.flagAction b Γ hΓ
    Prescribed.ContinuesOn Γ (fun z ↦ Subtype.val '' obs z) S := by
  let := D.flagAction b Γ hΓ
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  have fin : (ν.pt ⁻¹' {x}).Finite := Set.finite_coe_iff.mp (ν.finite_pointsFiber x)
  have := isDiscrete_iff_discreteTopology.mp fin.isDiscrete
  have im := hc.image _ (t.continuous_an wt).continuousOn
  obtain ⟨a,ha⟩ := im.nonempty
  have incl := im.isPreconnected.subset_connectedComponentIn ha sub
  rw [connectedComponentIn_eq_image (sub ha), connectedComponent_eq_singleton,
    image_singleton] at incl
  have := ht.proper
  obtain ⟨conn,inj⟩ := ht.comparison wt s₀
  obtain ⟨z,hz⟩ := (conn a).nonempty
  have loops : VanishingLoops (t.an wt ⁻¹' {a}) :=
    vanishing_of_injective (⟨t.an wt,t.continuous_an wt⟩ : C(ρ.An s₀,X.ratPt)) ⟨z,hz⟩ (inj z)
  have := fibre_lpc t a.val
  have := (pointFibre t wt a).symm.locallyPathConnectedSpace
  obtain ⟨U,ho,hu,B,hB,hq⟩ := Prescribed.continue_fibre hm hl
    ((t.isProperMap_an wt).isCompact_preimage isCompact_singleton) (conn a) loops
  exact ⟨U,ho,fun _ hw ↦ hu (incl (mem_image_of_mem _ hw)),B,hB,hq⟩

omit [IsOpenImmersion i] in
private theorem continuesOff_of_refinement {X : SchFT ℂ} {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ}
    [Smooth ρ] [IsSeparated ρ] (ν : X ⟶ J.reduced.obj) [IsFinite ν.hom]
    {t : Y ⟶ X.X} (ht : Tower t) (d : Y ⟶ L.Y) [IsProper d] [Surjective d]
    (wd : d ≫ L.π = ρ) (hc : ∀ z : L.π.An s₀, _root_.IsConnected (d.an wd ⁻¹' {z}))
    (sq : t ≫ ν.hom = d ≫ r)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ContinuesOff hr hΓ period := by
  let := D.flagAction b Γ hΓ
  have := hr.projective
  have := IsProjective.isProper r
  have := IsQuasiProjective.isSeparated L.π
  have := IsQuasiProjective.locallyOfFiniteType L.π
  have wt : t ≫ X.π = ρ := by
    rw [← ν.over, ← Category.assoc, sq, Category.assoc, hr.over, wd]
  intro x _ y hy
  let S := connectedComponentIn (r.an hr.over ⁻¹' {x}) y
  have con : _root_.IsConnected S :=
    ⟨⟨y,mem_connectedComponentIn hy⟩,isPreconnected_connectedComponentIn⟩
  have closed : IsClosed S := by
    have : CompactSpace ↥(r.an hr.over ⁻¹' {x}) := isCompact_iff_compactSpace.mp
      ((r.isProperMap_an hr.over).isCompact_preimage isCompact_singleton)
    unfold S
    rw [connectedComponentIn_eq_image hy]
    exact (isClosed_connectedComponent.isCompact.image continuous_subtype_val).isClosed
  have hd := d.isProperMap_an (s := s₀) wd
  have sur : Function.Surjective (d.an (s := s₀) wd) :=
    fun z ↦ (d.mem_range_an wd z).mpr (d.surjective _)
  have pre := Topology.IsCoinducing.isConnected_preimage_of_isClosed hc
    (hd.isClosedMap.isQuotientMap hd.continuous sur).isCoinducing closed con
  have sub : t.an wt '' (d.an wd ⁻¹' S) ⊆ ν.pt ⁻¹' {x} := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' : r.an hr.over (d.an wd z) = x :=
      connectedComponentIn_subset (r.an hr.over ⁻¹' {x}) y (show d.an wd z ∈ S from hz)
    change ν.pt (t.an wt z) = x
    refine Eq.trans ?_ hz'
    apply Subtype.ext
    change ν.hom.pt (t.pt z.val) = r.pt (d.pt z.val)
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, sq]
  let q := fun u ↦ period (J.objPoints (r.an hr.over u))
  have lifted := continue_over_tower (hΓ := hΓ) (obs := q ∘ d.an wd) ν ht wt
    (Prescribed.Lifts.pull d wd hl.flags) pre sub
  obtain ⟨U,ho,hu,B,_,proj,hor⟩ := Prescribed.ContinuesOn.descend_plots wd
    (obs := fun z ↦ Subtype.val '' q z) (S := S) hc lifted
  refine ⟨U,ho,hu,B,?_,proj⟩
  intro z hz
  obtain ⟨c,hc'⟩ := (L.π.smoothAt z.val.support).hasDim_an (x := z)
  exact ⟨_,c,hc',hor c.symm (c z) (c.symm_regAt (c.map_source hc')) (by rwa [c.left_inv hc'])⟩

omit [IsOpenImmersion i] in
/-- Higher-dimensional geometric criterion: a further modification of the
smooth resolution is a tower over a finite model (e.g. the normalization).
The further modification itself need not be a tower. Neither stabilizer
conditions nor connectedness of the original resolution fibres are assumed. -/
theorem continuesOff_of_dominated_tower {X : SchFT ℂ}
    (ν : X ⟶ J.reduced.obj) [IsFinite ν.hom]
    {U : Scheme.{0}} {u : U ⟶ Sp ℂ} {M : Resolution.Model u}
    {j : U ⟶ L.Y} [IsOpenImmersion j] {d : M.Y ⟶ L.Y}
    (hd : M.Resolves j L.π d) (hj : DenseRange j)
    {t : M.Y ⟶ X.X} (ht : Tower t) (sq : t ≫ ν.hom = d ≫ r)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ContinuesOff hr hΓ period := by
  have := hd.projective
  have := IsProjective.isProper d
  have := surjective_of_resolves hd hj
  have := IsQuasiProjective.isSeparated M.π
  exact continuesOff_of_refinement ν ht d hd.over
    (fun z ↦ connected_at_smooth hd hj z (L.π.smoothAt _)) sq hl

omit [IsOpenImmersion i] in
/-- The tower may already occur on the given resolution, with an arbitrary
finite last map, not necessarily an embedding or unramified. -/
theorem continuesOff_of_tower_finite {X : SchFT ℂ} (ν : X ⟶ J.reduced.obj) [IsFinite ν.hom]
    {t : L.Y ⟶ X.X} (ht : Tower t) (sq : t ≫ ν.hom = r)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ContinuesOff hr hΓ period := by
  have := IsQuasiProjective.isSeparated L.π
  refine continuesOff_of_refinement ν ht (𝟙 _) (Category.id_comp L.π) ?_
    (sq.trans (Category.id_comp r).symm) hl
  intro z
  rw [Scheme.Hom.an_id, preimage_id]
  exact isConnected_singleton
end Towers

#print axioms continuesOff_of_dominated_tower
#print axioms continuesOff_of_tower_finite
#print axioms model_dim_le
#print axioms finite_resolution_of_curve
#print axioms isolated_of_curve
#print axioms continuesOff_of_finite
#print axioms continuation_of_curve
#print axioms Part.removal_of_normal
#print axioms Part.connected_of_normal
#print axioms Comparison.atFlag_normalPart
#print axioms Comparison.germs_normalPart
#print axioms ContinuationData.normalizedGerms
#print axioms ContinuationData.normalizedFrame_period
#print axioms ContinuationData.ready_of_normalizedFrame
end Isolated
end Positive.TheoremSix
end
