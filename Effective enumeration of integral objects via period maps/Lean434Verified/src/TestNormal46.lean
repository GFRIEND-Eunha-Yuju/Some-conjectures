import TestLowArithmetic45
import TestIsolated45
import SevenPaperExact
import GenusIsolatedTransfer40

/-! # §7 → §6.1: normal charts of dimension at most two

The period hypothesis lives on the given resolution only. The bounds on
successive modifications use their common open, not quasi-finiteness of a
projective map. The exceptional complement need not be a finite set. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS OAI.NumberTheory.Vojta.Geometry
open Q478.Res Q478.Res.Glue Positive Positive.PathGeneration Positive.Active
open Positive.Whole Positive.Whole.ConnectedCurve
open scoped TensorProduct ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

namespace Positive.TheoremSix.Isolated.Normal46
open FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading Frame44

section Base
variable {X : Scheme.{0}} {R : Atlas (Sp ℂ)}

theorem normal_reduction (hn : nnNormal X) : nnNormal (AtlasReduction.red X) := by
  have : AlgebraicGeometry.IsReduced X := by
    refine @isReduced_of_isReduced_stalk _ fun x ↦ ?_
    have : IsDomain (X.presheaf.stalk x) := (hn x).1
    infer_instance
  obtain ⟨s,hs⟩ := AtlasReduction.exists_lift (𝟙 X)
  have : IsIso s := ⟨AtlasReduction.ι X,hs,by
    apply (cancel_mono (AtlasReduction.ι X)).mp
    rw [Category.assoc,hs,Category.comp_id,Category.id_comp]⟩
  exact nn_iso s hn

/-- Normality is needed only on the reduction. The chart itself may have nilpotents. -/
theorem isolated (J : ComplexAtlas R) (hn : nnNormal J.reduced.obj.X)
    (hd : topologicalKrullDim R.U ≤ 2) :
    (J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ.Finite ∧
      topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0 := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  exact Q478.TheoremSeven.isolated_of_normal_surface J.reduced.obj.π hn
    ((AtlasReduction.ι R.U).dim_le_of_locallyQuasiFinite.trans hd)

/-- Transport *both* hypotheses from the generic chart, before choosing a place. -/
theorem normal_at_place {S : Scheme.{0}} {K : IntermediateField ℚ ℂ}
    (b : Sp K ⟶ S) (p : X ⟶ S) (ρ : K →+* ℂ) [LocallyOfFiniteType (pullback.fst b p)]
    (hn : nnNormal (pullback b p)) (hd : topologicalKrullDim (pullback b p : Scheme.{0}) ≤ 2) :
    nnNormal (pullback (Sp.map ρ ≫ b) p) ∧
      topologicalKrullDim (pullback (Sp.map ρ ≫ b) p : Scheme.{0}) ≤ 2 := by
  let e := pullbackRightPullbackFstIso b p (Sp.map ρ)
  have sq := (IsPullback.of_hasPullback (Sp.map ρ) (pullback.fst b p)).flip
  exact ⟨nn_iso e.hom (nnNormal_fieldExtension sq hn),
    e.inv.dim_le_of_locallyQuasiFinite.trans ((field_pullback_dim_le sq).trans hd)⟩

/-- A dense open on a possibly reducible Noetherian surface meets every
component. In particular a point in its complement loses one step of height. -/
theorem boundary_dim [NoetherianSpace X] (hd : topologicalKrullDim X ≤ 2)
    {U : Set X} (ho : IsOpen U) (hu : Dense U) : topologicalKrullDim ↥Uᶜ ≤ 1 := by
  let F : Closeds X := ⟨Uᶜ, ho.isClosed_compl⟩
  let i := (Scheme.IdealSheafData.vanishingIdeal F).subschemeι
  have hi : Set.range i = Uᶜ := by
    rw [show i = _ from rfl, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  let e := i.isClosedEmbedding.isEmbedding.toHomeomorph
  rw [← hi, ← IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph,
    Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height]
  refine iSup_le fun x ↦ ?_
  have hx : i x ∉ U := hi.subset (mem_range_self x)
  obtain ⟨Z,hZ,hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    {i x} isIrreducible_singleton
  obtain ⟨y,hy⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
  obtain ⟨O,hO,hne,hs⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent Z hZ
  obtain ⟨z,hz,hzu⟩ := hu.inter_open_nonempty O hO hne
  have hyu : y ∈ U := (hy.specializes (hs hz)).mem_open ho hzu
  have hlt : i x < y := lt_of_le_not_ge
    (Scheme.le_iff_specializes.mpr (hy.specializes (hsub (mem_singleton _))))
    (fun h ↦ hx ((Scheme.le_iff_specializes.mp h).mem_open ho hyu))
  have hdy : Order.height y ≤ 2 := WithBot.coe_le_coe.mp
    ((Scheme.height_le_dim y).trans (by simpa using hd))
  have h1 : Order.height (i x) ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
      ((Order.height_add_one_le hlt).trans hdy)
  rw [i.height_of_isClosedImmersion] at h1
  exact_mod_cast h1

/-- Applies to the given model, the comparison model and each modification. -/
theorem model_bounds {U : Scheme.{0}} {π : U ⟶ Sp ℂ} (M : Resolution.Model π)
    (hd : topologicalKrullDim U ≤ 2) :
    topologicalKrullDim M.Y ≤ 2 ∧ topologicalKrullDim ↥(range M.j)ᶜ ≤ 1 := by
  have := IsQuasiProjective.locallyOfFiniteType M.π
  have : QuasiCompact M.π := IsQuasiProjective.quasiCompact
  have := LocallyOfFiniteType.isLocallyNoetherian M.π
  have := QuasiCompact.compactSpace_of_compactSpace M.π
  have : AlgebraicGeometry.IsNoetherian M.Y := {}
  have h := (model_dim_le M).trans hd
  exact ⟨h,boundary_dim h M.j.isOpenEmbedding.isOpen_range M.dense⟩

theorem patch_dim {S : Scheme.{0}} {B : Atlas S} {I : ComplexAtlas B} (Q : FinitePatch I) :
    topologicalKrullDim Q.O.X ≤ topologicalKrullDim B.U := by
  have := Q.et
  have := Q.onto
  have := Q.inc
  exact (dim_le_of_flat_surjective Q.g.hom).trans
    Q.v.hom.isOpenEmbedding.isInducing.topologicalKrullDim_le
end Base

variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries D.Q} {period : J.obj.ratPt → Set (D.Domain b)}

theorem isolated_after_resolution (hn : nnNormal J.reduced.obj.X) (hd : topologicalKrullDim R.U ≤ 2)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    IsolatedAfterResolution J :=
  .resolved (isolated J hn hd).2 hr hi hf ha hl

/-- The zero component really has dimension ≤ 0 even for a mixed node. -/
theorem zero_dim {B : Atlas (Sp ℂ)} {I : ComplexAtlas B} (S : Split I) :
    topologicalKrullDim S.zeroObj.X ≤ 0 := by
  have h : _root_.IsDiscrete (S.zero : Set B.U) := isDiscrete_iff_forall_mem_exists_isOpen.mpr
    fun y hy ↦ ⟨{y},(S.mem y).mp hy,inter_eq_self_of_subset_left (singleton_subset_iff.mpr hy)⟩
  have : DiscreteTopology S.zeroObj.X := isDiscrete_iff_discreteTopology.mp h
  exact topologicalKrullDim_zero_of_discreteTopology _

/-- A single comparison works for every finite reduced node. The exceptional
part is bounded on the scheme, not merely on the analytic rank open. -/
theorem frames_of_normal [IsAffine R.U] (hn : nnNormal J.reduced.obj.X)
    (hd : topologicalKrullDim R.U ≤ 2) (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over)) :
    ∃ C : Comparison J hr, topologicalKrullDim L.Y ≤ 2 ∧ topologicalKrullDim C.P.Y ≤ 2 ∧
      topologicalKrullDim C.T.Y ≤ 2 ∧ ∀ {B : Atlas (Sp ℂ)} (I : ComplexAtlas B)
      [AlgebraicGeometry.IsReduced I.obj.X] (f : I.obj ⟶ J.obj) [IsFinite f.hom]
      (l : B.R ⟶ R.R), l ≫ R.s = B.s ≫ f.hom → l ≫ R.t = B.t ≫ f.hom →
      topologicalKrullDim B.U ≤ 2 ∧ (bad (I := I) J f).Finite ∧
      ∃ S : Split I, topologicalKrullDim S.zeroObj.X ≤ 0 ∧ topologicalKrullDim S.atlas.U ≤ 2 ∧
        Pure.AfterResolution D b Γ hΓ (period ∘ (S.zeroInc ≫ f).pt) ∧
        ∃ (A : Isolated.Part S.complex J (S.inc ≫ f) C.hp) (E : A.Arrows),
          topologicalKrullDim A.N.Y ≤ 2 ∧ topologicalKrullDim ↥(range A.N.j)ᶜ ≤ 1 ∧
          S.atlas.s ⁻¹ᵁ A.U = S.atlas.t ⁻¹ᵁ A.U ∧ IsOpen A.W ∧ Dense A.W ∧
          (∀ d, (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d}).Finite ∧
            _root_.IsDiscrete (A.W ∩ (period ∘ A.toAtlas) ⁻¹' {d})) ∧
          Dense (interior {y ∈ A.W | FullAt D b Γ hΓ (period ∘ A.toAtlas) y}) ∧
          (0 < topologicalKrullDim B.U → ∃ y ∈ A.W, FullAt D b Γ hΓ (period ∘ A.toAtlas) y) ∧
          Dense (interior {z | E.Matched D b Γ hΓ period z}) ∧
          Whole45 E D b Γ hΓ period (zeroAtlas S) := by
  have dim := (isolated J hn hd).2
  obtain ⟨C,nodes⟩ := frames_of_modification hr hi dim hf ha hl
  have hred : topologicalKrullDim J.reduced.obj.X ≤ 2 :=
    (AtlasReduction.ι R.U).dim_le_of_locallyQuasiFinite.trans hd
  have hi' := i.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hred
  refine ⟨C,(model_dim_le L).trans hi', (model_dim_le C.P).trans
    (J.reduced.obj.π.smoothLocus.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hred),
    (model_dim_le C.T).trans hi',?_⟩
  intro B I _ f _ l hu hv
  obtain ⟨S,hzero,A,E,hA⟩ := nodes I f l hu hv
  have hB : topologicalKrullDim B.U ≤ 2 := f.hom.dim_le_of_locallyQuasiFinite.trans hd
  have hS : topologicalKrullDim S.atlas.U ≤ 2 := S.e.hom.dim_le_of_locallyQuasiFinite.trans hB
  obtain ⟨hN,hEx⟩ := model_bounds A.N (A.U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hS)
  exact ⟨hB,bad_finite (I := I) f dim,S,zero_dim S,hS,hzero,A,E,hN,hEx,hA⟩

#print axioms normal_at_place
#print axioms isolated_after_resolution
#print axioms frames_of_normal
#print axioms patch_dim
end Positive.TheoremSix.Isolated.Normal46
end
