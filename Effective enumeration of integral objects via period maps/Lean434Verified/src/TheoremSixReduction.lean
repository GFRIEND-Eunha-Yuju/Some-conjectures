import TheoremSixComparison
import PlaceBoundary

/-!
# §6. Reduction to positive normalized windows

Keep the prescribed real group.  A comparison is constructed from the given
resolution, not supplied on the smooth-locus resolution.  The recursive step
needs germs only on its chosen normal component, not descent to the original
singular space.  The dimension-zero alternative has no analytic input at all.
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
namespace Positive.TheoremSix.Isolated
open FibreNerve FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}
    {period : J.obj.ratPt → Set (D.Domain b)}

/-- The stabilizer test is on the original values, only outside the open
of the given resolution. No tests refer to the choice of common resolution. -/
def StableOff (J : ComplexAtlas R) {Z : Scheme.{0}} (i : Z ⟶ J.reduced.obj.X)
    (hΓ : Γ ≤ realIsometries D.Q) (period : J.obj.ratPt → Set (D.Domain b)) : Prop :=
  letI := D.domainAction b Γ hΓ
  ∀ x ∉ locus i J.reduced.obj.π (Sp.pt (.id ℂ)),
    ∃ a, Prescribed.FixedNear Γ (period ∘ J.objPoints) x a

namespace Comparison
variable {hr : L.Resolves i J.reduced.obj.π r} (C : Comparison J hr)

/-- Transfer along the smooth side of the comparison, including all its
exceptional points. The lifted period on this model need not be quasi-finite. -/
theorem transfer_flags [Countable Γ]
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (hs : StableOff J i hΓ period) :
    letI := D.flagAction b Γ hΓ
    Prescribed.Lifts Γ (fun y ↦ Subtype.val '' period (J.objPoints (C.p.an C.hp.over y))) := by
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  refine Prescribed.transfer C.right C.dense hm (C.pure_common hl).flags ?_
  intro x hx
  rw [C.open_eq] at hx
  obtain ⟨a,ha⟩ := hs (C.p.an C.hp.over x) hx
  exact Or.inr ⟨a.val, Pure.fixed_flags hΓ
    (ha.pull (C.p.continuous_an C.hp.over).continuousAt rfl)⟩

/-- The equality of the maps to the original chart holds everywhere, not
only over the rank open of the positive modification. -/
theorem part_flags [Countable Γ] {f : I.obj ⟶ J.obj} (A : Part I J f C.hp)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (hs : StableOff J i hΓ period) :
    letI := D.flagAction b Γ hΓ
    Prescribed.Lifts Γ (fun y ↦ Subtype.val '' period (A.toAtlas y)) := by
  let := D.flagAction b Γ hΓ
  rw [A.toAtlas_eq]
  exact Prescribed.Lifts.pull A.b A.overBase (C.transfer_flags hl hs)
end Comparison

/-- A finite comparison to a zero-dimensional chart has no positive
normalized component. This also applies to nonreduced or empty charts. -/
theorem no_patch_of_dim_zero (hd : topologicalKrullDim R.U ≤ 0)
    (P : ImmersedPatch J) : False := by
  have : IsSFT J.obj.π := J.objFT
  have := LocallyOfFiniteType.isLocallyNoetherian J.obj.π
  have := LocallyOfFiniteType.jacobsonSpace J.obj.π
  have := QuasiCompact.compactSpace_of_compactSpace J.obj.π
  have : AlgebraicGeometry.IsNoetherian R.U := {}
  have hm : ∀ T : IrreducibleCloseds R.U, IsMax T := Order.krullDim_nonpos_iff_forall_isMax.mp hd
  have hf : (closedPoints R.U).Finite := by
    apply Set.Finite.of_finite_image (f := fun z : R.U ↦ ({z} : Set R.U)) _
      (fun _ _ _ _ he ↦ Set.singleton_injective he)
    apply NoetherianSpace.finite_irreducibleComponents.subset
    rw [irreducibleComponents_eq_maximals_closed]
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨⟨hz,isIrreducible_singleton⟩,?_⟩
    intro T hT hsub
    exact hm ⟨{z},isIrreducible_singleton,hz⟩ (b := ⟨T,hT.2,hT.1⟩) hsub
  have := P.finite
  have : IsSFT P.J.obj.π := P.J.objFT
  have := LocallyOfFiniteType.jacobsonSpace P.J.obj.π
  have hp : (closedPoints P.R.U).Finite :=
    (P.f.hom.finite_preimage hf).subset P.f.hom.closePoints_subset_preimage_closedPoints
  have := JacobsonSpace.discreteTopology hp
  exact P.pos.not_ge (topologicalKrullDim_zero_of_discreteTopology _)

/-! ## The ambient coordinates and the only scalar extension test -/

/-- Choose an affine embedding with a *finite ordinal* as its coordinate
index. In particular no presentation of a normalized component is an input. -/
theorem affine_coordinates (I : ComplexAtlas B) [IsAffine B.U] :
    ∃ (m : ℕ) (t : I.obj.X ⟶ 𝔸(Fin m; Sp ℂ)),
      t ≫ (𝔸(Fin m; Sp ℂ) ↘ Sp ℂ) = I.obj.π ∧ IsClosedImmersion t := by
  have : IsSFT I.obj.π := I.objFT
  obtain ⟨σ,hσ,t,ht,ht'⟩ := exists_isClosedImmersion_affineSpace I.obj.π
  let e := Finite.equivFin σ
  let a := AffineSpace.reindex e.symm (Sp ℂ)
  let a' := AffineSpace.reindex e (Sp ℂ)
  have : IsIso a := by
    refine ⟨a',?_,?_⟩
    · unfold a a'
      ext1 <;> simp
    · unfold a a'
      ext1 <;> simp
  refine ⟨_,t ≫ a,?_,inferInstance⟩
  rw [Category.assoc,AffineSpace.reindex_over,ht]

/-- One embedding chosen internally, before any resolution of this node. -/
theorem coordinates (I : ComplexAtlas B) [IsAffine B.U] :
    ∃ (m : ℕ) (e : I.obj.ratPt → Cn m),
      Ambient e (locus I.obj.π.smoothLocus.ι I.obj.π (Sp.pt (.id ℂ))) := by
  have : IsSFT I.obj.π := I.objFT
  obtain ⟨m,t,w,_⟩ := affine_coordinates I
  have sm : Smooth (I.obj.π.smoothLocus.ι ≫ I.obj.π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  exact ⟨m,_,affine_ambient sm t w⟩

abbrev regular (I : ComplexAtlas B) : Set I.obj.ratPt :=
  locus I.obj.π.smoothLocus.ι I.obj.π (Sp.pt (.id ℂ))

/-- The missing analytic normality statement refers to the intrinsic smooth
locus of the component. It does not refer to a modification, a period, or its
exceptional set. It is vacuous for a smooth component. -/
def NormalTest (I : ComplexAtlas B) [IsAffine B.U] : Prop :=
  let E := (coordinates I).choose_spec
  ∀ x ∉ regular I, NormalProjectionAt E.choose_spec.embed.continuous (regular I) x

theorem normalTest_smooth (I : ComplexAtlas B) [IsAffine B.U] [Smooth I.obj.π] :
    NormalTest I := by
  intro x hx
  apply (hx _).elim
  unfold regular Q478.Res.Glue.locus
  rw [I.obj.π.smoothLocus.range_ι,Scheme.Hom.smoothLocus_eq_top]
  trivial

namespace Part
variable {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p} (A : Part I J f hp)

/-- Passing from the smooth locus to the comparison open does not incur an
extra removal condition. At a nonsmooth point, the finitely many deleted
*smooth* points can be avoided. At a smooth point use the local equation. -/
theorem remove_finite {m : ℕ} {e : I.obj.ratPt → Cn m} (he : Ambient e (regular I))
    (hn : ScalarRemovable e (regular I)) (fin : (bad (I := I) J f).Finite) :
    Ambient e (locus A.U.ι I.obj.π (Sp.pt (.id ℂ))) ∧
      ScalarRemovable e (locus A.U.ι I.obj.π (Sp.pt (.id ℂ))) := by
  have : IsSFT I.obj.π := I.objFT
  have eq (z : I.obj.ratPt) : z ∈ regular I ↔ z.val.support ∈ I.obj.π.smoothLocus := by
    unfold regular Q478.Res.Glue.locus
    rw [I.obj.π.smoothLocus.range_ι]
    rfl
  refine ⟨⟨he.embed,he.hol,fun z hz ↦ he.immersive z ((eq z).mpr ((A.mem_open z).mp hz).1)⟩,?_⟩
  intro x u c hu
  by_cases hx : x ∈ regular I
  · have sm : I.obj.π.SmoothAt x.val.support := by
      refine ⟨I.obj.π.fpAt _,?_⟩
      have hh := (eq x).mp hx
      rw [Scheme.Hom.mem_smoothLocus] at hh
      exact hh
    obtain ⟨h,hh,hne,hr⟩ := equation_of_open A.U.ι.isOpenEmbedding.isOpen_range A.dense x
    obtain ⟨g,hg,eg⟩ := hol_extension_of_equation (R := locus A.U.ι I.obj.π (Sp.pt (.id ℂ)))
      (u := u) (C := c) (sm.hasDim_an (x := x)) hh hne hr (by
        filter_upwards [hu] with z hz hzr
        obtain ⟨bound,v,hv,hv'⟩ := hz hzr
        exact ⟨bound,((holAt_iff.mpr (contMDiffAt_iff_contDiffAt.mp hv).analyticAt).comp
          (he.hol z)).congr hv'.symm⟩)
    obtain ⟨d,hd,ed⟩ := (he.immersive x hx).exists_retract
    have edx : d (e x) = x := ed.self_of_nhds
    have hv : HolAt (g ∘ d) (e x) := RegAt.comp (by rwa [edx]) hd
    refine ⟨g ∘ d,contMDiffAt_iff_contDiffAt.mpr hv.analyticAt.contDiffAt,?_⟩
    filter_upwards [eg,ed] with z hz hed hzR
    exact (hz hzR).trans (congrArg g hed.symm)
  · have avoid := (fin.inter_of_left (regular I)).isClosed.isOpen_compl.eventually_mem
      (show x ∈ (bad (I := I) J f ∩ regular I)ᶜ from fun h ↦ hx h.2)
    obtain ⟨v,hv,ev⟩ := hn x u c (by
      filter_upwards [hu,avoid] with z hz hav hzR
      exact hz ((A.mem_open z).mpr ⟨(eq z).mp hzR,fun h ↦ hav ⟨h,hzR⟩⟩))
    exact ⟨v,hv,ev.mono fun z hz hm ↦ hz ((eq z).mpr ((A.mem_open z).mp hm).1)⟩
end Part

section Germs
/-- An actual local flag and its pullbacks to complex coordinate domains. -/
def AtFlag (G : Type) [Group G] {M : Model V} [MulAction G (Flag M)] (obs : I.obj.ratPt → Set (Flag M)) (x : I.obj.ratPt) : Prop :=
  ∃ (U : Set I.obj.ratPt) (F : I.obj.ratPt → Flag M), IsOpen U ∧ x ∈ U ∧
    (∀ y ∈ U, HolAt F y ∧ MulAction.orbit G (F y) = obs y) ∧
    ∀ {n : ℕ} (φ : Cn n → I.obj.ratPt) (t : Cn n), HolAt φ t → φ t ∈ U →
      Horizontal (fun w ↦ (F (φ w)).fil) t

/- Only germwise factorization is used here. The lifts to the resolution
need not agree between different centres. -/
variable {G : Type} [Group G] {M : Model V} [MulAction G (Flag M)]

theorem AtFlag.of_factor {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ} {s : (Sp ℂ).pt ℂ}
    {obs : I.obj.ratPt → Set (Flag M)} {up : ρ.An s → Set (Flag M)}
    (hl : Prescribed.Lifts G up) (x : I.obj.ratPt) (d : I.obj.ratPt → ρ.An s) (hd : HolAt d x)
    (eq : up ∘ d =ᶠ[𝓝 x] obs) : AtFlag (I := I) G obs x := by
  obtain ⟨O,hO,hm,K,hor,proj⟩ := hl (d x)
  have test {n : ℕ} (φ : Cn n → ρ.An s) (t : Cn n) (hφ : HolAt φ t) (hz : φ t ∈ O) :
      Horizontal (fun w ↦ (K (φ w)).fil) t := by
    obtain ⟨_,c,hc,hh⟩ := hor _ hz
    apply (hh.comp (φ := c ∘ φ) (z := t) ((c.regAt hc).comp hφ).analyticAt).congr
    filter_upwards [hφ.continuousAt.eventually (c.eventually_left_inv hc)] with z he
    exact congrArg (fun y ↦ (K y).fil) he
  have hol (y : ρ.An s) (hy : y ∈ O) : HolAt K y := by
    obtain ⟨_,c,hc,_⟩ := hor _ hy
    have hcs := c.symm_regAt (c.map_source hc)
    have hm' : c.symm (c y) ∈ O := by rwa [c.left_inv hc]
    have h : HolAt (K ∘ c.symm) (c y) := by
      apply flag_horizontal_hol
      filter_upwards [hcs.eventually, hcs.continuousAt.eventually (hO.eventually_mem hm')]
        with z hz hmem
      exact test c.symm z hz hmem
    apply (h.comp (c.regAt hc)).congr
    filter_upwards [c.eventually_left_inv hc] with z hz
    exact congrArg K hz
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp
    (hd.eventually.and ((hd.continuousAt.eventually (hO.eventually_mem hm)).and eq))
  refine ⟨U,K ∘ d,ho,hx,fun y hy ↦ ?_, ?_⟩
  · obtain ⟨hy',hh,he⟩ := hu hy
    exact ⟨(hol _ hh).comp hy', (proj _ hh).trans he⟩
  · intro n φ t hφ ht
    exact test (d ∘ φ) t ((hu ht).1.comp hφ) (hu ht).2.1

/-- The estimate may use germs on this normalized part only. -/
theorem germs_of_flags {obs : I.obj.ratPt → Set (Flag M)}
    (hf : ∀ d, (obs ⁻¹' {d}).Finite) (ha : ∀ r, obs (I.source r) = obs (I.target r))
    (hat : ∀ x, AtFlag (I := I) G obs x) :
    ∃ L : ∀ x : I.obj.ratPt, PathGeneration.LiftGerm (Flag M) x,
      (∀ i z, MulAction.orbit G ((L i).val z) = obs z.val) ∧
      I.GermOrbits G L ∧ ∀ x, (L x).BranchHorizontal := by
  choose U F ho hm hp ht using hat
  have : IsSFT I.obj.π := I.objFT
  let L : ∀ x : I.obj.ratPt, PathGeneration.LiftGerm (Flag M) x := fun i ↦
    ⟨U i, ho i, hm i, fun z ↦ F i z.val,
     fun y ↦ ((hp i _ y.property).1).comp regAt_subtype_val, fun d ↦ by
      apply Set.Finite.isDiscrete
      apply (Set.Finite.preimage (f := (Subtype.val : U i → I.obj.ratPt))
        Subtype.val_injective.injOn (hf (MulAction.orbit G d))).subset
      intro y hy
      change F i y.val = d at hy
      change obs y.val = MulAction.orbit G d
      rw [← (hp i _ y.property).2, hy]⟩
  refine ⟨L, fun i z ↦ (hp i _ z.property).2, ?_, ?_⟩
  · intro i j r hi hj
    apply MulAction.mem_orbit_iff.mp
    apply MulAction.orbit_eq_iff.mp
    symm
    exact ((hp i _ hi).2.trans (ha r)).trans (hp j _ hj).2.symm
  · intro i
    apply (L i).branchHorizontal_iff.mpr
    intro Z _ a j y hy hs
    obtain ⟨c,hc⟩ := hs.hasDim_an (x := y)
    have hφ : HolAt (j ∘ c.symm) (c y) := (a.regAt_an rfl _).comp (c.symm_regAt (c.map_source hc))
    have hu : (j ∘ c.symm) (c y) ∈ U i := by rw [Function.comp_apply, c.left_inv hc]; exact hy
    refine ⟨_,c,F i ∘ j ∘ c.symm,hc,?_,?_⟩
    · filter_upwards [hφ.continuousAt.eventually ((ho i).eventually_mem hu)] with w hw
      exact ⟨hw,rfl⟩
    · exact (horizontal_iff_griffiths ((hp i _ hu).1.comp hφ)).mp (ht i _ _ hφ hu)

end Germs

attribute [local instance] ImmersedPatch.laws ImmersedPatch.affine ImmersedPatch.finite
  ImmersedPatch.arr ImmersedPatch.immersed

/-- On a positive node disjoint from the singular locus one uses the inverse
alone. Smooth nodes have the requisite scalar extension automatically. -/
def Test (P : ImmersedPatch J) : Prop :=
  (bad (I := P.J) J P.f).Nonempty → ¬ Smooth P.J.obj.π → NormalTest P.J

namespace Comparison
variable {hr : L.Resolves i J.reduced.obj.π r} (C : Comparison J hr)

include L in
/-- A stabilizer on the base works on *every* finite comparison through the
same point. No separate stabilizer condition on a modified space is needed. -/
theorem fixed_bad (hi : DenseRange i) (hs : StableOff J i hΓ period)
    (P : ImmersedPatch J) (x : P.J.obj.ratPt) (hx : x ∈ bad (I := P.J) J P.f) :
    letI := D.flagAction b Γ hΓ
    ∃ a, Prescribed.FixedNear Γ (fun y ↦ Subtype.val '' period (P.f.pt y)) x a := by
  let := D.domainAction b Γ hΓ
  let := D.flagAction b Γ hΓ
  let g := J.objPoints.symm ∘ P.f.pt
  have hx' : g x ∉ locus i J.reduced.obj.π (Sp.pt (.id ℂ)) := by
    intro he
    apply hx
    obtain ⟨k,hk,_⟩ := factor_open (i := i) (π := J.reduced.obj.π)
      (by rw [← L.over]; infer_instance) hi
    obtain ⟨z,hz⟩ : (g x).val.support ∈ range i := he
    exact ⟨k z,by rw [← Scheme.Hom.comp_apply,hk,hz]; rfl⟩
  obtain ⟨a,ha⟩ := hs _ hx'
  have hz := ha.pull (f := g) (z := x)
    ((J.hol_objPoints_symm (P.f.pt x)).comp (P.f.regAt_pt x)).continuousAt rfl
  have eq : (period ∘ J.objPoints) ∘ g = period ∘ P.f.pt := by funext y; simp [g]
  rw [eq] at hz
  exact ⟨a.val,Pure.fixed_flags hΓ hz⟩

include C in
/-- Construct horizontal germs for the prescribed real group. The only
nontrivial descent is over the finite inverse image of the original singular
locus. In particular no finiteness of a period on a resolution is imposed. -/
theorem germs [Countable Γ] (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ r, period (J.source r) = period (J.target r))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (hs : StableOff J i hΓ period) (P : ImmersedPatch J) (hn : Test P) :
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
    have : IsSFT P.J.obj.π := P.J.objFT
    have hm : Prescribed.Translates Γ (D.model b) :=
      Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
        (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
    obtain ⟨U,ho,hxU,F,proj,hol,hor,_⟩ := Prescribed.descent_at (period := q) hm
      A.resolves A.dense he hrem fin (C.part_flags A hl hs) x
      (fun _ ↦ Or.inr (fixed_bad (L := L) hi hs P x hx))
    exact ⟨U,F,ho,hxU,fun y hy ↦ ⟨hol y hy,proj y hy⟩,hor⟩
  have hx' : J.objPoints.symm (P.f.pt x) ∈ locus J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π
      (Sp.pt (.id ℂ)) := not_not.mp hx
  obtain ⟨d,hd,he⟩ := inverse_on_open C.hp (Sp.pt (.id ℂ)) _ hx'
  have hφ := (J.hol_objPoints_symm (P.f.pt x)).comp (P.f.regAt_pt x)
  apply AtFlag.of_factor (C.transfer_flags hl hs) x _ (hd.comp (f := J.objPoints.symm ∘ P.f.pt) hφ)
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

/-- The period, its fibres, its invariance and the lift are on the original
input. `stable` and `normal` are additional sufficient tests, not consequences
of the isolated-singularity assumption. -/
structure Hypotheses (J : ComplexAtlas R) {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X}
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    (hr : L.Resolves i J.reduced.obj.π r) (hΓ : Γ ≤ realIsometries D.Q)
    (period : J.obj.ratPt → Set (D.Domain b)) : Prop where
  dense : DenseRange i
  dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0
  finite : ∀ d, (period ⁻¹' {d}).Finite
  arrows : ∀ r, period (J.source r) = period (J.target r)
  lift : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)
  stable : StableOff J i hΓ period
  normal : ∀ P : ImmersedPatch J, Test P

namespace Hypotheses
variable [Countable Γ] [IsAffine R.U] {hr : L.Resolves i J.reduced.obj.π r}
    (h : Hypotheses J hr hΓ period) (P : ImmersedPatch J)

include h in
theorem representatives :
    letI := D.flagAction b Γ hΓ
    ∃ K : ∀ x : P.J.obj.ratPt, PathGeneration.LiftGerm (Flag (D.model b)) x,
      (∀ i z, MulAction.orbit Γ ((K i).val z) = Subtype.val '' period (P.f.pt z.val)) ∧
      P.J.GermOrbits Γ K ∧ ∀ x, (K x).BranchHorizontal := by
  obtain ⟨C⟩ := compare_exists hr h.dense
  exact C.germs h.dense h.dim h.finite h.arrows h.lift h.stable P (h.normal P)

/-- The germs live on the normalized component, so the finite comparison
inside the frame construction is the identity, not a second pullback. -/
def frame :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    SelectedFrame Γ W (h.representatives P).choose (𝟙 P.J.obj) P.patch := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  have : IsFinite (𝟙 P.J.obj : P.J.obj ⟶ P.J.obj).hom :=
    inferInstanceAs (IsFinite (𝟙 P.J.obj.X))
  exact Classical.choice (SelectedFrame.exists_of_comparison (G := Γ) (H := W)
    P.normal P.pos P.patch (𝟙 P.J.obj) (𝟙 P.R.R)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    (h.representatives P).choose_spec.2.1
    (holAt_subgroupAction b D.Q (Complex.I ^ D.weight) (D.form b) Γ hΓ)
    (h.representatives P).choose_spec.2.2)

/-- In particular the system tested below uses the original orbit on every
chart of the frame, not just a pointwise unrelated system of horizontal flags. -/
theorem frame_period :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    let F := h.frame P
    ∀ x y, y ∈ F.A x → MulAction.orbit Γ (F.q x y) = Subtype.val '' period (P.f.pt y) := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  intro F x y hy
  rw [F.eq,Function.comp_apply,PathGeneration.LiftGerm.extend_eq _ (y := (𝟙 P.J.obj : P.J.obj ⟶ P.J.obj).pt y) (F.sub x hy),
    (h.representatives P).choose_spec.1]
  simp only [SFT.pt_id]

/-- Only the maximal test divisor for this actual frame enters the estimate. -/
def boundary (Y : WindowCompletion P.patch.O) : Set Y.T.X :=
  letI := D.flagAction b Γ hΓ
  letI := finiteDimensional_real b
  (h.frame P).maxBoundary Y.tori

theorem boundary_spec (Y : WindowCompletion P.patch.O) :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    let F := h.frame P
    SNC Y.T.π (h.boundary P Y) ∧
      (∀ t : F.Restriction, Y.tori.divisor (t.selected Y.tori) = h.boundary P Y) ∧
      IsGreatest {E : Set Y.T.X | IsClosed E ∧ (boundaryIdeal E).IsCartier ∧
        E ⊆ (Set.range Y.j.hom)ᶜ ∧ DiscTest F.B F.C.covering F.C.laws Y.j E} (h.boundary P Y) := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  exact ⟨(h.frame P).maxBoundary_snc Y.tori,fun t ↦ t.selected_divisor Y.tori,
    (h.frame P).maxBoundary_isGreatest Y.tori⟩

/-- This version does not even ask for a compactification as data. -/
def BigStandard : Prop :=
  ∀ P : ImmersedPatch J, let Y := Output.PlaceBoundary.standardWindow P
    Big (logCanonical Y.T.π (h.boundary P Y))

/-- A completion can instead be chosen independently on each window. -/
def BigOnSome : Prop :=
  ∀ P : ImmersedPatch J, ∃ Y : WindowCompletion P.patch.O,
    Big (logCanonical Y.T.π (h.boundary P Y))

theorem some_of_standard (big : h.BigStandard) : h.BigOnSome :=
  fun P ↦ ⟨Output.PlaceBoundary.standardWindow P,big P⟩
end Hypotheses

/-- Only the analytical witnesses are forgotten here, after the component and
its finite quotient have been fixed by the arithmetic normalization step. -/
inductive WindowReady (P : ImmersedPatch J) : Prop where
  | mk {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
      [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
      [SMulCommClass G ℝ H]
      {K : ∀ x : P.J.obj.ratPt, PathGeneration.LiftGerm (Flag M) x}
      (F : SelectedFrame G H K (𝟙 P.J.obj) P.patch)
      (sec : RankSections F.B F.C.covering F.C.laws)

/-- Unlike the old isolated input this has no prescribed model over the
smooth locus, no exceptional germs, and no estimate over all possible lifts. -/
inductive Reduction (J : ComplexAtlas R) : Prop where
  | zero (hd : topologicalKrullDim R.U ≤ 0)
  | isolated {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
      {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
      {hr : L.Resolves i J.reduced.obj.π r}
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
      {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
      {hΓ : Γ ≤ realIsometries D.Q} {period : J.obj.ratPt → Set (D.Domain b)}
      (h : Hypotheses J hr hΓ period) (big : ∀ [IsAffine R.U], h.BigOnSome)

theorem Reduction.ready [IsAffine R.U] (input : Reduction J) (P : ImmersedPatch J) :
    WindowReady P := by
  cases input with
  | zero hd => exact (no_patch_of_dim_zero hd P).elim
  | @isolated Z i _ L r hr V _ _ _ W _ _ D b Γ _ hΓ period h big =>
    let := D.flagAction b Γ hΓ
    let := finiteDimensional_real b
    obtain ⟨Y,hy⟩ := big P
    exact .mk (h.frame P) ((h.frame P).singleModel_of_maxBoundary Y.tori Y.dense hy).sections

#print axioms Comparison.germs
#print axioms Hypotheses.frame_period
#print axioms Hypotheses.boundary_spec
#print axioms Reduction.ready
end Positive.TheoremSix.Isolated
end

/-! ## The normalized recursive step: a different germ family on each component -/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec
variable {S : Scheme.{0}} {D : Atlas S} {W : SchFT ℂ} {a : W.X ⟶ D.U}
    {R₀ : Atlas (Sp ℂ)} {J₀ : ComplexAtlas R₀} {σ : Sp ℂ ⟶ S}

attribute [local instance] ImmersedPatch.laws ImmersedPatch.affine ImmersedPatch.finite
  ImmersedPatch.arr ImmersedPatch.immersed FinitePatch.ne FinitePatch.inc FinitePatch.onto
  FinitePatch.et FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT

/-- Select the actual normalized component first, then restrict the closed
node to the smooth open. The comparison at this point is an immersion. -/
theorem AtlasData.of_reduced_part [IsAffine D.U] {R : Atlas (Sp ℂ)} [GroupoidLaws R]
    (J : ComplexAtlas R) (hp : J.base = R.p) (hconn : SaturatedConnected J)
    (hc : IsClosedImmersion (prod.lift W.π a)) (hσ : W.π ≫ σ = a ≫ D.p)
    (U : W.X.Opens) [QuasiCompact U.ι] [IsFinite U.ι.fromNormalization]
    (hn : nnNormal U.ι.normalization)
    (e : J.obj ⟶ normScheme W U) [IsOpenImmersion e.hom] [IsClosedImmersion e.hom]
    (hd : 0 < topologicalKrullDim R.U) (hdense : Dense ((e ≫ normMap W U).hom ⁻¹' (U : Set W.X)))
    (l : R.R ⟶ D.R) (tgt : IsPullback l R.t D.t ((e ≫ normMap W U).hom ≫ a))
    (src : R.s ≫ (e ≫ normMap W U).hom ≫ a = l ≫ D.s)
    (P : RelativeScalarAtlas D σ J₀) (est : ∀ I : ImmersedPatch J₀, TheoremSix.Isolated.WindowReady I) :
    AtlasData D (normMap W U) a U := by
  have : IsFinite (normMap W U).hom := inferInstanceAs (IsFinite U.ι.fromNormalization)
  have : IsAffine (normScheme W U).X := node_affine hc (normMap W U)
  have hf : IsAffine R.U := isAffine_of_isAffineHom e.hom
  have hn' := nnNormal_of_open e.hom hn
  have : IsFinite (e ≫ normMap W U).hom :=
    inferInstanceAs (IsFinite (e.hom ≫ (normMap W U).hom))
  obtain ⟨f,hfin,hu,b,hb,_,hs,pb⟩ := P.finite_comparison J hσ.symm hc (e ≫ normMap W U) l tgt src
  obtain ⟨Q,hsub⟩ := FinitePatch.exists_in J hp hn' hconn hd ((e ≫ normMap W U).hom ⁻¹ᵁ U) hdense
  have good : range ((Q.v ≫ e) ≫ normMap W U).hom ⊆ range U.ι := by
    rw [Category.assoc,U.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hsub (mem_range_self x)
  have imm := P.window_immersion hσ hc U e Q.v f hu good
  let I : ImmersedPatch J₀ := ⟨R,J,hp,hn',hconn,hd,f,b,hs,pb,Q⟩
  obtain ⟨F,sec⟩ := est I
  exact F.atlas hn' e l tgt src good sec

/-- Only a positive component of the normalization is needed; isolated points
are never asked to carry positive-dimensional estimates. -/
theorem normalStep_of_reduced_relative [S.IsSeparated] [GroupoidLaws D] [IsAffine D.U]
    (P : RelativeScalarAtlas D σ J₀) (est : ∀ I : ImmersedPatch J₀, TheoremSix.Isolated.WindowReady I) :
    PlaceFiber.NormalStepAt D σ := by
  intro W a hσ _ hd _ hc U hq hf _ hi _ ha hn he
  obtain ⟨h,_,hb,hs⟩ := he
  have : AlgebraicGeometry.IsReduced U.ι.normalization := by
    refine @isReduced_of_isReduced_stalk _ fun x => ?_
    have : IsDomain (U.ι.normalization.presheaf.stalk x) := (hn x).1
    infer_instance
  have laws := NormAction.laws D U a h hb hs
  obtain ⟨C⟩ := exists_part (NormAction.complex D U a h hb hs) (positive_normalization U hd)
  have laws' := C.laws
  have ht := C.target (NormAction.target D U a h hb hs)
  have hs' := C.source (NormAction.source D U a h hb hs)
  rw [← Category.assoc] at ht hs'
  have hp : C.complex.base = C.atlas.p := C.e.over.symm
  have hnorm : IsFinite (normMap W U).hom := hf
  have hop : IsOpenImmersion C.inc.hom := C.op
  have hcl : IsClosedImmersion C.inc.hom := C.cl
  exact (AtlasData.of_reduced_part C.complex hp C.saturatedConnected hc hσ U hn C.inc C.pos
    (part_dense U C.inc) _ ht hs'.w.symm P est).interior.pair.cover

#print axioms normalStep_of_reduced_relative
end Positive.Active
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
universe u v i
namespace Positive.Output.PlaceReduction
open PlaceBoundary
open PlaceRaw PlaceDecode PlaceDecodeSearch PlaceInput PlaceCodes PlacePresentation PlaceCount
open Descent AtlasComparison AtlasYoneda StackTransport PlaceNormalize PlaceSyntax PlaceDeep
open Active Positive.PathGeneration

/-- A completion witnessing bigness may depend on the patch. The same program
also retains the independent §6 route. Only the algebraic normalization step,
not any analytic datum, is transported between the embeddings. -/
theorem covers_reduction :
    CoversSomeEmbedding.{u,v} program.{u,v} (fun J =>
      TheoremSix.Isolated.Reduction J ∨ TheoremSix.Input J) := by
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
theorem partrec_reduction_prepared :
    ∃ g : Input →. Reply, Partrec g ∧ Partrec (count (answers g)) ∧
      (∀ c, g c = Part.some none ↔ ¬ Decodes c) ∧
      (∀ c, g (prepare c) = g c) ∧
      (∀ c l, g c = Part.some (some l) → Normal l ∧ (l.map PlaceCodes.read).Nodup ∧
        count (answers g) c = Part.some l.length) ∧
      CoversSomeEmbedding.{u,v} g (fun J =>
        TheoremSix.Isolated.Reduction J ∨ TheoremSix.Input J) :=
  ⟨program.{u,v},partrec_program,partrec_count (partrec_answers partrec_program),
    program_reject,program_prepare,fun _ _ => program_success,covers_reduction⟩

/-- A sufficient isolated or zero-dimensional criterion for the actual
program of §5, on the raw arithmetic equations. `Answer.once` classifies
precisely the objects extending over the given integral stack. -/
theorem theorem_6_1 :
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
        TheoremSix.Isolated.Reduction (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic))) →
      ∃! l, Answer program.{u,v} c T t.present h.generic l := by
  intro c K _ rows d w k r v p q E unitCode invCode rep S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  intro hq hE
  rintro ⟨ρ,reduction⟩
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  obtain ⟨l,hl,exactL,_⟩ := covers_reduction.{u,v} c K rows d w k r v p q E unitCode invCode
    rep S h D F t U A B T hv H hq hE ⟨ρ,.inl reduction⟩
  exact answer_of_exact hl exactL

/-- For an affine atlas one may first choose a prepared code and only then
supply the stack, its presentation tests, a complex place and the geometric
proof. This is existence of an encoding, not a decision test for stackhood. -/
theorem affine_reduction {K : IntermediateField ℚ ℂ} [NumberField K]
    {rows : List (List (𝓞 K))} {S : Finset (FinPlace K)} (h : Presents S rows)
    (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
    [IsAffine D.U] [LocallyOfFiniteType D.p] :
    ∃ (U A B : Type) (_ : CommRing U) (_ : CommRing A) (_ : CommRing B)
      (_ : Algebra U A) (d w k : ℕ) (T : Chart D U A B d w k) (c : Input),
      WellFormed c ∧ PlaceSyntax.parse c = some c ∧
      ∀ (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
        [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
        [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
        (t : Tests F D),
        (∃ ρ : K →+* ℂ,
          letI := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
          TheoremSix.Isolated.Reduction (RelativeDiagonal.J₀ D (Sp.map ρ ≫ h.generic))) →
        ∃! l, Answer program.{u,v} c T t.present h.generic l := by
  obtain ⟨U,A,B,_,_,_,_,d,w,k,T,c,hw,hp,hi⟩ := affine_prepared.{u,v} h D
  refine ⟨U,A,B,_,_,_,_,d,w,k,T,c,hw,hp,?_⟩
  rintro F _ _ t ⟨ρ,reduction⟩
  let := ChartFiniteType.pullback_sft T (Sp.map ρ ≫ h.generic)
  have sep : (placeOpen K (products rows)).toScheme.IsSeparated := by
    refine ⟨?_⟩
    rw [← CategoryTheory.Limits.terminal.comp_from (placeOpen K (products rows)).ι]
    infer_instance
  have : IsAffine (RelativeDiagonal.R₀ D (Sp.map ρ ≫ h.generic)).U :=
    ChartFiniteType.fiber_affine T _
  have step := normalStep_of_reduced_relative (RelativeDiagonal.scalarAtlas D
    (Sp.map ρ ≫ h.generic)) reduction.ready
  obtain ⟨l,hl,exactL⟩ := program_correct c _ (hi F t
    (PlaceFiber.normal_of_embedding K h.generic ρ step))
  exact answer_of_exact hl exactL

#print axioms affine_reduction
#print axioms covers_reduction
#print axioms partrec_reduction_prepared
#print axioms theorem_6_1
end Positive.Output.PlaceReduction
end
