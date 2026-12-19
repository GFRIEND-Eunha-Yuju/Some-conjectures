import SixStableOff

/-!
# §6. From continuation on the given resolution to normalized windows

A node needs more than unrelated germs at points of its modification. The
image of a connected exceptional fibre of the node has connected inverse
image in the common model. Thus one continuation on the given resolution
suffices for that whole fibre. Descend first to the smooth comparison model,
then on the normal node using the original scalar removal test. The rank and
arrow data on arbitrary reduced nodes use the very same comparison.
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

/-- Descend a *single* representative near a set, not one independently
chosen representative at each point. The open is the complement of the
proper image of the excluded set. No finiteness on a modification is used. -/
theorem Prescribed.ContinuesOn.descend_plots
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {G : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    {X Y : Scheme.{0}} {π : X ⟶ Sp ℂ} {ρ : Y ⟶ Sp ℂ} {s : (Sp ℂ).pt ℂ}
    [LocallyOfFiniteType π] {p : Y ⟶ X} [IsProper p] [Surjective p]
    (wp : p ≫ π = ρ) {obs : π.An s → Set (Flag M)} {S : Set (π.An s)}
    (hc : ∀ x : π.An s, _root_.IsConnected (p.an wp ⁻¹' {x}))
    (h : Prescribed.ContinuesOn G (obs ∘ p.an wp) (p.an wp ⁻¹' S)) :
    ∃ U : Set (π.An s), IsOpen U ∧ S ⊆ U ∧ ∃ B : π.An s → Flag M,
      ContinuousOn B U ∧ (∀ z ∈ U, MulAction.orbit G (B z) = obs z) ∧
      ∀ {n : ℕ} (φ : Cn n → π.An s) (a : Cn n), HolAt φ a → φ a ∈ U →
        Horizontal (fun w ↦ (B (φ w)).fil) a := by
  obtain ⟨T,ht,hs,L,hL,hq⟩ := h
  let U := (p.an wp '' Tᶜ)ᶜ
  have ho : IsOpen U := ((p.isProperMap_an wp).isClosedMap _ ht.isClosed_compl).isOpen_compl
  have sub : S ⊆ U := by
    rintro _ hx ⟨y,hy,rfl⟩
    exact hy (hs hx)
  have hu : p.an wp ⁻¹' U ⊆ T := by
    intro y hy
    exact not_not.mp fun hny ↦ hy ⟨y,hny,rfl⟩
  have cnt (z) (hz : z ∈ U) : (L '' (p.an wp ⁻¹' {z})).Countable := by
    apply (Prescribed.orbit_fibre G (obs z)).mono
    rintro _ ⟨w,hw,rfl⟩
    change p.an wp w = z at hw
    subst z
    exact hq w (hu hz)
  obtain ⟨B,he,cont,_,hor,_⟩ := exists_horizontal_descent wp ho
    (G := L) (fun z hz ↦ hL z (hu hz)) (fun z _ ↦ (hc z).isPreconnected) cnt
  refine ⟨U,ho,sub,B,cont,?_,hor⟩
  intro z hz
  obtain ⟨w,rfl⟩ := (p.mem_range_an wp z).mpr (p.surjective _)
  exact (congrArg (MulAction.orbit G) (he (show w ∈ p.an wp ⁻¹' U from hz))).trans
    (hq w (hu hz))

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

attribute [local instance] ImmersedPatch.laws ImmersedPatch.affine ImmersedPatch.finite
  ImmersedPatch.arr ImmersedPatch.immersed

namespace Comparison
variable {hr : L.Resolves i J.reduced.obj.π r} (C : Comparison J hr)

/-- A compact connected subset of a comparison fibre is covered by one
branch. Its full inverse image on the common model is connected, even
when the fibre on the original resolution is disconnected. -/
theorem continues_on_image [Countable Γ] (hs : ContinuesOff hr hΓ period)
    {x : J.reduced.obj.ratPt} (hx : x ∉ locus i J.reduced.obj.π (Sp.pt (.id ℂ)))
    {S : Set (C.P.π.An (Sp.pt (.id ℂ)))} (hk : IsCompact S) (hc : _root_.IsConnected S)
    (hS : S ⊆ C.p.an C.hp.over ⁻¹' {x}) :
    letI := D.flagAction b Γ hΓ
    Prescribed.ContinuesOn Γ (fun y ↦ Subtype.val '' period (J.objPoints (C.p.an C.hp.over y))) S := by
  let := D.flagAction b Γ hΓ
  have := IsQuasiProjective.isSeparated C.P.π
  have := IsQuasiProjective.locallyOfFiniteType C.P.π
  have := C.right.projective
  have := IsProjective.isProper C.b
  have := surjective_of_resolves C.right C.dense
  let F := C.b.an C.right.over ⁻¹' S
  have fibres (y : C.P.π.An (Sp.pt (.id ℂ))) := (C.right_fibre y).2.1
  have hp := C.b.isProperMap_an (s := Sp.pt (.id ℂ)) C.right.over
  have sur : Function.Surjective (C.b.an (s := Sp.pt (.id ℂ)) C.right.over) :=
    fun y ↦ (C.b.mem_range_an C.right.over y).mpr (C.b.surjective _)
  have hF : _root_.IsConnected F :=
    Topology.IsCoinducing.isConnected_preimage_of_isClosed fibres
      (hp.isClosedMap.isQuotientMap hp.continuous sur).isCoinducing hk.isClosed hc
  have sub : C.a.an C.left.over '' F ⊆ r.an hr.over ⁻¹' {x} := by
    rintro _ ⟨w,hw,rfl⟩
    exact (congrFun C.square w).trans (hS (show C.b.an C.right.over w ∈ S from hw))
  have im := hF.image _ (C.a.continuous_an C.left.over).continuousOn
  obtain ⟨y,hy⟩ := im.nonempty
  have incl := im.isPreconnected.subset_connectedComponentIn hy sub
  let q := fun z ↦ Subtype.val '' period (J.objPoints z)
  have lifted : Prescribed.ContinuesOn Γ ((q ∘ C.p.an C.hp.over) ∘ C.b.an C.right.over) F := by
    rw [Function.comp_assoc, ← C.square, ← Function.comp_assoc]
    exact Prescribed.ContinuesOn.pull C.a C.left.over (hs x hx y (sub hy))
      (fun _ hw ↦ incl (mem_image_of_mem _ hw))
  obtain ⟨U,ho,hu,B,_,proj,hor⟩ := Prescribed.ContinuesOn.descend_plots C.right.over
    (obs := q ∘ C.p.an C.hp.over) (S := S) fibres lifted
  refine ⟨U,ho,hu,B,?_,proj⟩
  intro z hz
  obtain ⟨c,hc'⟩ := (C.P.π.smoothAt z.val.support).hasDim_an (x := z)
  exact ⟨_,c,hc',hor c.symm (c z) (c.symm_regAt (c.map_source hc')) (by rwa [c.left_inv hc'])⟩

/-- At a bad point descend through the modification of the normalized
part itself. Its fibre, rather than the fibre of the singular atlas,
is connected by scalar removability. -/
theorem at_bad_of_continuation [Countable Γ] (hi : DenseRange i)
    (hs : ContinuesOff hr hΓ period) {f : I.obj ⟶ J.obj} (A : Part I J f C.hp)
    {m : ℕ} {e : I.obj.ratPt → Cn m} (he : Ambient e (locus A.U.ι I.obj.π (Sp.pt (.id ℂ))))
    (hn : ScalarRemovable e (locus A.U.ι I.obj.π (Sp.pt (.id ℂ))))
    (x : I.obj.ratPt) (hx : x ∈ bad (I := I) J f) :
    letI := D.flagAction b Γ hΓ
    AtFlag (I := I) Γ (fun y ↦ Subtype.val '' period (f.pt y)) x := by
  let := D.flagAction b Γ hΓ
  have : IsSFT I.obj.π := I.objFT
  have := A.resolves.projective
  have := IsProjective.isProper A.q
  have := A.surj
  have := IsQuasiProjective.isSeparated A.N.π
  let t := J.objPoints.symm (f.pt x)
  have ht : t ∉ locus i J.reduced.obj.π (Sp.pt (.id ℂ)) := by
    intro h
    apply hx
    obtain ⟨k,hk,_⟩ := factor_open (i := i) (π := J.reduced.obj.π)
      (by rw [← L.over]; infer_instance) hi
    obtain ⟨z,hz⟩ : t.val.support ∈ range i := h
    exact ⟨k z,by rw [← Scheme.Hom.comp_apply,hk,hz]; rfl⟩
  let F := A.q.an A.resolves.over ⁻¹' {x}
  have hc := resolution_connected A.resolves A.dense he.embed.continuous hn
  have hk : IsCompact F := (A.q.isProperMap_an A.resolves.over).isCompact_preimage isCompact_singleton
  have cb := A.b.continuous_an (s := Sp.pt (.id ℂ)) A.overBase
  have sub : A.b.an A.overBase '' F ⊆ C.p.an C.hp.over ⁻¹' {t} := by
    rintro _ ⟨w,hw,rfl⟩
    change A.q.an A.resolves.over w = x at hw
    change C.p.an C.hp.over (A.b.an A.overBase w) = t
    apply J.objPoints.injective
    rw [show J.objPoints t = f.pt x from J.objPoints.apply_symm_apply _]
    exact (congrFun A.toAtlas_eq w).symm.trans (congrArg f.pt hw)
  have lift := C.continues_on_image hs ht (hk.image cb) ((hc x).image _ cb.continuousOn) sub
  let q := fun u ↦ Subtype.val '' period u
  have pulled : Prescribed.ContinuesOn Γ ((q ∘ f.pt) ∘ A.q.an A.resolves.over) F := by
    change Prescribed.ContinuesOn Γ (q ∘ A.toAtlas) F
    rw [A.toAtlas_eq]
    exact Prescribed.ContinuesOn.pull A.b A.overBase lift (fun _ hw ↦ mem_image_of_mem _ hw)
  obtain ⟨U,ho,hu,B,cont,proj,hor⟩ := Prescribed.ContinuesOn.descend_plots A.resolves.over
    (obs := q ∘ f.pt) (S := {x}) hc pulled
  refine ⟨U,B,ho,hu (mem_singleton x),fun z hz ↦ ⟨?_,proj z hz⟩,hor⟩
  refine flag_hol_of_removable he (analytic_resolution A.resolves (Sp.pt (.id ℂ)) A.dense).2.1
    hn ho cont ?_ hz
  intro n φ a hφ ha _
  apply flag_horizontal_hol (F := B ∘ φ)
  filter_upwards [hφ.eventually,hφ.continuousAt.eventually (ho.eventually_mem ha)] with w hw hw'
  exact hor φ w hw hw'

include C in
/-- Same germs as in `Comparison.germs`. At a bad centre the continuation
is descended along two proper maps, not converted into stabilizer data. -/
theorem germs_of_continuation [Countable Γ] (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ r, period (J.source r) = period (J.target r))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (hs : ContinuesOff hr hΓ period) (P : ImmersedPatch J) (hn : Test P) :
    letI := D.flagAction b Γ hΓ
    ∃ K : ∀ x : P.J.obj.ratPt, PathGeneration.LiftGerm (Flag (D.model b)) x,
      (∀ i z, MulAction.orbit Γ ((K i).val z) = Subtype.val '' period (P.f.pt z.val)) ∧
      P.J.GermOrbits Γ K ∧ ∀ x, (K x).BranchHorizontal := by
  let := D.flagAction b Γ hΓ
  let q := fun x : P.J.obj.ratPt ↦ Subtype.val '' period (P.f.pt x)
  have fin (d : Set (Flag (D.model b))) : (q ⁻¹' {d}).Finite := by
    have hp (y : J.obj.ratPt) : (P.f.pt ⁻¹' {y}).Finite :=
      Set.finite_coe_iff.mp (P.f.finite_pointsFiber y)
    apply ((hf (Subtype.val ⁻¹' d)).biUnion (fun x _ ↦ hp x)).subset
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨P.f.pt x,?_,rfl⟩
    change period (P.f.pt x) = Subtype.val ⁻¹' d
    change Subtype.val '' period (P.f.pt x) = d at hx
    rw [← hx, Set.preimage_image_eq _ Subtype.val_injective]
  apply germs_of_flags (I := P.J) (G := Γ) fin
  · intro z
    obtain ⟨u,hu,hv⟩ := arrows_of_squares P.J J P.f P.b P.source P.target.w z
    simp only [q,← hu,← hv,ha u]
  intro x
  by_cases hx : x ∈ bad (I := P.J) J P.f
  · obtain ⟨A⟩ := part_exists P.conn P.normal P.pos P.f C.hp dim
    have ht : NormalTest P.J := by
      by_cases h : Smooth P.J.obj.π
      · exact normalTest_smooth _
      exact hn ⟨x,hx⟩ h
    let E := (coordinates P.J).choose_spec
    obtain ⟨he,hrem⟩ := A.remove_finite E.choose_spec
      (scalarRemovable_normal E.choose_spec.embed.continuous ht) (bad_finite (I := P.J) P.f dim)
    exact C.at_bad_of_continuation hi hs A he hrem x hx
  have hx' : J.objPoints.symm (P.f.pt x) ∈ locus J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π
      (Sp.pt (.id ℂ)) := not_not.mp hx
  obtain ⟨d,hd,he⟩ := inverse_on_open C.hp (Sp.pt (.id ℂ)) _ hx'
  have hφ := (J.hol_objPoints_symm (P.f.pt x)).comp (P.f.regAt_pt x)
  apply AtFlag.of_factor (C.transfer_flags_of_continuation hl hs) x _
    (hd.comp (f := J.objPoints.symm ∘ P.f.pt) hφ)
  filter_upwards [hφ.continuousAt.eventually he] with y hy
  change C.p.an C.hp.over (d (J.objPoints.symm (P.f.pt y))) = J.objPoints.symm (P.f.pt y) at hy
  simp only [q,Function.comp_apply,hy,Homeomorph.apply_symm_apply]
end Comparison

/-! ## A frame constructed before any positivity hypothesis -/
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Positive.TransportAdapter PathGeneration.LocalSystem Q478.Twelve.PeriodFrames
open Q478.Cover Q478.Cover.BoundaryInertia Active.LogPullback
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.inc
  WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj

/-- Geometric data before any normality or positivity test. -/
structure ContinuationData (J : ComplexAtlas R) {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X}
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    (hr : L.Resolves i J.reduced.obj.π r) (hΓ : Γ ≤ realIsometries D.Q)
    (period : J.obj.ratPt → Set (D.Domain b)) : Prop where
  dense : DenseRange i
  dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0
  finite : ∀ d, (period ⁻¹' {d}).Finite
  arrows : ∀ r, period (J.source r) = period (J.target r)
  lift : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)
  continues : ContinuesOff hr hΓ period

namespace ContinuationData
variable [Countable Γ] [IsAffine R.U] {hr : L.Resolves i J.reduced.obj.π r}
    (h : ContinuationData J hr hΓ period)

/-- Fix exactly the comparison furnished by the node theorem. -/
def comparison : Comparison J hr :=
  (isolated_nodes_global_of_continuation hr h.dense h.dim h.finite h.arrows h.lift h.continues).choose

/-- At an arbitrary reduced finite node, before restricting to a normalized
window, the arrows and the germ covering use the same representatives. -/
theorem at_node :
    ∀ {B : Atlas (Sp ℂ)} (I : ComplexAtlas B)
      [AlgebraicGeometry.IsReduced I.obj.X] (f : I.obj ⟶ J.obj) [IsFinite f.hom]
      (l : B.R ⟶ R.R), l ≫ R.s = B.s ≫ f.hom → l ≫ R.t = B.t ≫ f.hom →
      ∃ S : Split I, Pure.AfterResolution D b Γ hΓ (period ∘ (S.zeroInc ≫ f).pt) ∧
        ∃ (A : Part S.complex J (S.inc ≫ f) h.comparison.hp) (E : A.Arrows),
          S.atlas.s ⁻¹ᵁ A.U = S.atlas.t ⁻¹ᵁ A.U ∧
          (∀ d, (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d}).Finite ∧
            _root_.IsDiscrete (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d})) ∧
          Dense (interior {y ∈ A.W | FullAt D b Γ hΓ (period ∘ A.toAtlas) y}) ∧
          (0 < topologicalKrullDim B.U →
            ∃ y ∈ A.W, FullAt D b Γ hΓ (period ∘ A.toAtlas) y) ∧
          Dense (interior {z | E.Matched D b Γ hΓ period z}) ∧ E.Global D b Γ hΓ period :=
  (isolated_nodes_global_of_continuation hr h.dense h.dim h.finite h.arrows h.lift h.continues).choose_spec

variable (normal : ∀ P : ImmersedPatch J, Test P) (P : ImmersedPatch J)

include h normal in
theorem representatives :
    letI := D.flagAction b Γ hΓ
    ∃ K : ∀ x : P.J.obj.ratPt, PathGeneration.LiftGerm (Flag (D.model b)) x,
      (∀ i z, MulAction.orbit Γ ((K i).val z) = Subtype.val '' period (P.f.pt z.val)) ∧
      P.J.GermOrbits Γ K ∧ ∀ x, (K x).BranchHorizontal := by
  exact h.comparison.germs_of_continuation h.dense h.dim h.finite h.arrows h.lift
    h.continues P (normal P)

/-- The germs live on the normalized component, so the finite comparison
inside the frame construction is the identity, not a second pullback. -/
def frame :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    SelectedFrame Γ W (h.representatives normal P).choose (𝟙 P.J.obj) P.patch := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  have : IsFinite (𝟙 P.J.obj : P.J.obj ⟶ P.J.obj).hom :=
    inferInstanceAs (IsFinite (𝟙 P.J.obj.X))
  exact Classical.choice (SelectedFrame.exists_of_comparison (G := Γ) (H := W)
    P.normal P.pos P.patch (𝟙 P.J.obj) (𝟙 P.R.R)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    (h.representatives normal P).choose_spec.2.1
    (holAt_subgroupAction b D.Q (Complex.I ^ D.weight) (D.form b) Γ hΓ)
    (h.representatives normal P).choose_spec.2.2)

/-- In particular the system tested below uses the original orbit on every
chart of the frame, not just a pointwise unrelated system of horizontal flags. -/
theorem frame_period :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    let F := h.frame normal P
    ∀ x y, y ∈ F.A x → MulAction.orbit Γ (F.q x y) = Subtype.val '' period (P.f.pt y) := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  intro F x y hy
  rw [F.eq,Function.comp_apply,PathGeneration.LiftGerm.extend_eq _ (y := (𝟙 P.J.obj : P.J.obj ⟶ P.J.obj).pt y) (F.sub x hy),
    (h.representatives normal P).choose_spec.1]
  simp only [SFT.pt_id]

/-- Only this frame's maximal boundary, on one completion per window. -/
def BigOnSome : Prop :=
  letI := D.flagAction b Γ hΓ
  letI := finiteDimensional_real b
  ∀ P : ImmersedPatch J, ∃ Y : WindowCompletion P.patch.O,
    Big (logCanonical Y.T.π ((h.frame normal P).maxBoundary Y.tori))

/-- This is the unmodified `WindowReady` consumed by normalization. -/
theorem ready (big : h.BigOnSome normal) : WindowReady P := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  obtain ⟨Y,hy⟩ := big P
  let F := h.frame normal P
  exact .mk F (F.singleModel_of_maxBoundary Y.tori Y.dense hy).sections
end ContinuationData

/-- The zero case needs no analytic data. On positive nodes the two
remaining tests are the original scalar removal and logarithmic bigness. -/
inductive ContinuationReduction (J : ComplexAtlas R) : Prop where
  | zero (hd : topologicalKrullDim R.U ≤ 0)
  | isolated {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
      {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
      {hr : L.Resolves i J.reduced.obj.π r}
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
      {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
      {hΓ : Γ ≤ realIsometries D.Q} {period : J.obj.ratPt → Set (D.Domain b)}
      (h : ContinuationData J hr hΓ period) (normal : ∀ P : ImmersedPatch J, Test P)
      (big : ∀ [IsAffine R.U], h.BigOnSome normal)

/-- The old isolated criterion still works *with its own bigness proof*.
The two choices of germs and then frames are definitionally equal: they
choose from the same predicates, whose existence proofs are irrelevant. -/
theorem Reduction.toContinuation (input : Reduction J) : ContinuationReduction J := by
  cases input with
  | zero hd => exact .zero hd
  | @isolated Z i _ L r hr V _ _ _ W _ _ D b Γ _ hΓ period h big =>
    let data : ContinuationData J hr hΓ period :=
      ⟨h.dense,h.dim,h.finite,h.arrows,h.lift,(h.stable.rigidOff h.lift).continuesOff h.lift⟩
    refine .isolated data h.normal ?_
    intro aff P
    obtain ⟨Y,hy⟩ := big P
    exact ⟨Y,hy⟩

theorem ContinuationReduction.ready [IsAffine R.U] (input : ContinuationReduction J)
    (P : ImmersedPatch J) : WindowReady P := by
  cases input with
  | zero hd => exact (no_patch_of_dim_zero hd P).elim
  | isolated h normal big => exact h.ready normal P big

#print axioms Comparison.at_bad_of_continuation
#print axioms ContinuationData.at_node
#print axioms ContinuationData.frame_period
#print axioms Reduction.toContinuation
#print axioms ContinuationReduction.ready
end Isolated
end Positive.TheoremSix
end

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped Classical
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v
namespace Positive.Output.PlaceReduction
open PlaceBoundary
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open Active Positive.PathGeneration

/-- A completion witnessing bigness may depend on the patch. The same program
also retains the independent §6 route. Only the algebraic normalization step,
not any analytic datum, is transported between the embeddings. -/
theorem covers_continuation :
    CoversSomeEmbedding.{u,v} program.{u,v} (fun J =>
      TheoremSix.Isolated.ContinuationReduction J ∨ TheoremSix.Input J) := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  rintro ⟨ρ,route⟩
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have progress : PlaceFiber.NormalStepAt D (Sp.map ρ ≫ h.generic) := by
    rcases route with fresh | six
    · have := ChartFiniteType.obj_affine T
      have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U :=
        ChartFiniteType.fiber_affine T _
      exact normalStep_of_reduced_relative (RelativeDiagonal.scalarAtlas D _) fresh.ready
    · exact TheoremSix.normal_step T _ openQuotients six
  obtain ⟨l,hl,exactL⟩ := program_correct.{u,v} c _
    (.chart K rows d w k r v p q E unitCode invCode rep S h D F t U A B T
      hv H hq hE (PlaceFiber.normal_of_embedding K h.generic ρ progress))
  obtain ⟨hn,_,hc⟩ := program_success hl
  exact ⟨l,hl,exactL,hn,hc⟩

/-- A single prepared program, with a partial recursive count. No geometric
witness (not even a choice of embedding) is an argument to this program. -/
theorem partrec_continuation_prepared :
    ∃ g : Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      (∀ c, g c = Part.some none ↔ ¬ Decodes c) ∧
      (∀ c, g (prepare c) = g c) ∧
      (∀ c l, g c = Part.some (some l) → Normal l ∧ (l.map PlaceCodes.read).Nodup ∧
        count (answers g) c = Part.some l.length) ∧
      CoversSomeEmbedding.{u,v} g (fun J =>
        TheoremSix.Isolated.ContinuationReduction J ∨ TheoremSix.Input J) :=
  ⟨program.{u,v},partrec_program,partrec_count (partrec_answers partrec_program),
    program_reject,program_prepare,fun _ _ => program_success,covers_continuation⟩

/-- A sufficient isolated or zero-dimensional criterion for the actual
program of §5, on the raw arithmetic equations. `Answer.once` classifies
precisely the objects extending over the given integral stack. -/
theorem theorem_6_1_of_continuation :
  ∀ (c : Input) (K : IntermediateField ℚ ℂ) [NumberField K] (rows : List (List (𝓞 K)))
      (d w k r : ℕ) (v : Fin w → ZeroJoin.Code) (p : Fin d → ZeroJoin.Code)
      (q : Fin k → ZeroJoin.Code) (E : Fin r → MvPolynomial (Fin k) (𝓞 K))
      (unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K)) (invCode : Fin d → ZeroJoin.Code)
      (_ : PlaceRaw.Represents c K rows v p q E unitCode invCode)
      (S : Finset (FinPlace K)) (h : Presents S rows)
      (D : Atlas (placeOpen K (products rows)).toScheme)
      (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
      [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
      [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
      (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (T : Chart D U A B d w k),
      letI := coefficients T
      ∀ (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ∀ (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l)),
      (∃ ρ : K →+* ℂ,
        letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
        TheoremSix.Isolated.ContinuationReduction (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic))) →
      ∃! l, Answer program.{u,v} c T t.present h.generic l := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  rintro ⟨ρ,reduction⟩
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  obtain ⟨l,hl,exactL,_⟩ := covers_continuation.{u,v} c K rows d w k r v p q E unitCode invCode
    rep S h D F t U A B T hv H hq hE ⟨ρ,.inl reduction⟩
  exact answer_of_exact hl exactL

#print axioms partrec_continuation_prepared
#print axioms theorem_6_1_of_continuation
end Positive.Output.PlaceReduction
end
