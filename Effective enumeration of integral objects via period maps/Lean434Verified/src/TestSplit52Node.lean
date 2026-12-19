import TestComponent52Model
import TestNormal51Node

/-! # Arithmetic comparisons for the actual closed nodes of a normal surface

The singular locus is computed on the reduced node, not on its normalization.
It suffices to know normality on the reduction of one complex fibre. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Q478.Res.Glue
open Positive Positive.Active Positive.PathGeneration Positive.TheoremSix.Isolated
namespace Positive.Whole.Split52
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

private theorem smooth_eq {X : Scheme.{0}} {k : Type} [Field k] {u v : X ⟶ Sp k}
    [LocallyOfFinitePresentation u] [LocallyOfFinitePresentation v] (h : u = v) :
    u.smoothLocus = v.smoothLocus := by subst v; rfl

variable {S Z : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S}
  {b : Sp K ⟶ S} {π : Z ⟶ Sp K} {a : Z ⟶ D.U} [LocallyOfFiniteType D.p]

/-- The whole nonsmooth locus over the ground field, without a purity,
normality or saturation assumption on the reduced closed node. -/
theorem node_finite [QuasiCompact D.p] (hn : nnNormal (pullback b D.p))
    (hd : topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 2)
    (e : π ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift π a e)]
    [AlgebraicGeometry.IsReduced Z] :
    letI := node_locallyOfFiniteType e
    ((π.smoothLocus : Set Z)ᶜ).Finite := by
  have := node_locallyOfFiniteType e
  have h := (Normal51.node_isolated (pullback.fst b D.p) (pullback.lift π a e) hn hd).1
  rwa [smooth_eq (pullback.lift_fst π a e)] at h

variable {S' : Scheme.{0}} {R : Atlas S'} {J : ComplexAtlas R}

/-- A single scalar atlas suffices. Factor the complexified closed node
through the reduction, then descend finiteness along the surjective projection. -/
theorem node_finite_at_place (ρ : K →+* ℂ) (C : RelativeScalarAtlas D (Sp.map ρ ≫ b) J)
    (hn : nnNormal J.reduced.obj.X) (hd : topologicalKrullDim R.U ≤ 2)
    (e : π ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift π a e)]
    [AlgebraicGeometry.IsReduced Z] :
    letI := node_locallyOfFiniteType e
    ((π.smoothLocus : Set Z)ᶜ).Finite := by
  have := node_locallyOfFiniteType e
  let u := pullback.fst π (Sp.map ρ)
  let σ := pullback.snd π (Sp.map ρ)
  have sq := IsPullback.of_hasPullback π (Sp.map ρ)
  have := node_isReduced_baseChange e sq
  have ec : σ ≫ Sp.map ρ ≫ b = (u ≫ a) ≫ D.p := by
    rw [← Category.assoc,← sq.w,Category.assoc,e,Category.assoc]
  have := node_relative_closed_baseChange e sq ec
  let j := pullback.lift σ (u ≫ a) ec ≫ C.base.isoPullback.inv
  have hj : IsClosedImmersion j := by unfold j; infer_instance
  obtain ⟨l,hl⟩ := AtlasReduction.exists_lift j
  have : IsClosedImmersion (l ≫ AtlasReduction.ι R.U) := by rw [hl]; exact hj
  have := IsClosedImmersion.of_comp l (AtlasReduction.ι R.U)
  have hπ : l ≫ J.reduced.obj.π = σ := by
    change l ≫ AtlasReduction.ι R.U ≫ J.base = σ
    rw [← Category.assoc,hl]
    unfold j
    rw [Category.assoc,C.base.isoPullback_inv_fst,pullback.lift_fst]
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have hf := (Normal51.node_isolated J.reduced.obj.π l hn
    ((AtlasReduction.ι R.U).dim_le_of_locallyQuasiFinite.trans hd)).1
  rw [smooth_eq hπ,← smoothLocus_field_pullback sq] at hf
  have : Surjective u := MorphismProperty.of_isPullback (P := @Surjective) sq.flip (field_fpqc ρ).2.1
  refine (hf.image u).subset ?_
  intro x hx
  obtain ⟨y,rfl⟩ := u.surjective x
  exact ⟨y,hx,rfl⟩

variable [NumberField K] [GroupoidLaws D] [IsAffineHom D.p] [QuasiCompact D.t]

/-- The action is recovered on test schemes, before choosing the field. -/
private theorem resolve_node (e : π ≫ b = a ≫ D.p)
    [IsClosedImmersion (pullback.lift π a e)] [AlgebraicGeometry.IsReduced Z]
    (pos : 0 < topologicalKrullDim Z) (hs : NodeSaturated D a π)
    (hf : letI := node_locallyOfFiniteType e; ((π.smoothLocus : Set Z)ᶜ).Finite) :
    ∃ (A : AtlasAction D a π) (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F),
      ∀ {Y : Scheme.{0}} (u : Y ⟶ Z) (πF : Y ⟶ Sp F)
        (sq : IsPullback u πF π (Sp.map (IntermediateField.inclusion h).toRingHom)),
        letI := (node_affine_finiteType_baseChange e sq).2.1
        ∃ (P : Resolution.Model (πF.smoothLocus.ι ≫ πF)) (p : P.Y ⟶ Y)
          (L : AtlasAction.ArithmeticStage (A.baseChange sq)) (m : L.X ⟶ P.Y),
          P.Resolves πF.smoothLocus.ι πF p ∧ Surjective p ∧ nnNormal L.X ∧ m ≫ p = L.p ∧
          IsProjective m ∧ Surjective m ∧ 0 < topologicalKrullDim L.X := by
  have := node_isAffineHom e
  have := node_locallyOfFiniteType e
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨A⟩ := atlasAction_of_saturated D a π (by
    intro X x y h₁ h₂
    apply (cancel_mono (prod.lift π a)).mp
    rw [prod.comp_lift,prod.comp_lift,h₁,h₂]) hs
  obtain ⟨F,hF,h,res⟩ := AtlasAction.ArithmeticStage.arithmetic_resolution A e
    (hf.subset fun _ hx ↦ hx.2)
  refine ⟨A,F,hF,h,?_⟩
  intro Y u πF sq
  have := (node_affine_finiteType_baseChange e sq).2.1
  obtain ⟨P,p,L,m,hp,sp,hn,hm⟩ := res u πF sq
  have := hp.projective
  have : IsIso (p ∣_ πF.smoothLocus) := by
    have k := (isIso_iff_range_subset_isoLocus hp.isPullback).mp (by infer_instance)
    rw [πF.smoothLocus.range_ι] at k
    exact isIso_restrict_iff.mpr k
  obtain ⟨proj,_,onto⟩ := IsolatedCentre.comparison_image (O := πF.smoothLocus) L.dense m hm
  have sm : Surjective m := onto.mpr (by
    rw [← πF.smoothLocus.range_ι,hp.preimage]; exact P.dense)
  have : Surjective L.p := by rw [← hm]; infer_instance
  have := IsProjective.isProper L.p
  exact ⟨P,p,L,m,hp,sp,hn,hm,proj,sm,
    positive_of_dominant_universallyClosed L.p (positive_field_pullback sq pos)⟩

/-- The normal generic surface case of the node quantifier of `CertificateCondition`.
The extension works for every cartesian realization of this node over `F`. -/
theorem node_arithmetic_resolution (hn : nnNormal (pullback b D.p))
    (hd : topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 2)
    (e : π ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift π a e)]
    [AlgebraicGeometry.IsReduced Z] (pos : 0 < topologicalKrullDim Z) (hs : NodeSaturated D a π) :
    ∃ (A : AtlasAction D a π) (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F),
      ∀ {Y : Scheme.{0}} (u : Y ⟶ Z) (πF : Y ⟶ Sp F)
        (sq : IsPullback u πF π (Sp.map (IntermediateField.inclusion h).toRingHom)),
        letI := (node_affine_finiteType_baseChange e sq).2.1
        ∃ (P : Resolution.Model (πF.smoothLocus.ι ≫ πF)) (p : P.Y ⟶ Y)
          (L : AtlasAction.ArithmeticStage (A.baseChange sq)) (m : L.X ⟶ P.Y),
          P.Resolves πF.smoothLocus.ι πF p ∧ Surjective p ∧ nnNormal L.X ∧ m ≫ p = L.p ∧
          IsProjective m ∧ Surjective m ∧ 0 < topologicalKrullDim L.X :=
  resolve_node e pos hs (node_finite hn hd e)

/-- The same comparison from the normal-surface hypotheses on just one
complex scalar atlas. No period or connectedness assumption is involved. -/
theorem node_arithmetic_resolution_at_place (ρ : K →+* ℂ)
    (C : RelativeScalarAtlas D (Sp.map ρ ≫ b) J) (hn : nnNormal J.reduced.obj.X)
    (hd : topologicalKrullDim R.U ≤ 2)
    (e : π ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift π a e)]
    [AlgebraicGeometry.IsReduced Z] (pos : 0 < topologicalKrullDim Z) (hs : NodeSaturated D a π) :
    ∃ (A : AtlasAction D a π) (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F),
      ∀ {Y : Scheme.{0}} (u : Y ⟶ Z) (πF : Y ⟶ Sp F)
        (sq : IsPullback u πF π (Sp.map (IntermediateField.inclusion h).toRingHom)),
        letI := (node_affine_finiteType_baseChange e sq).2.1
        ∃ (P : Resolution.Model (πF.smoothLocus.ι ≫ πF)) (p : P.Y ⟶ Y)
          (L : AtlasAction.ArithmeticStage (A.baseChange sq)) (m : L.X ⟶ P.Y),
          P.Resolves πF.smoothLocus.ι πF p ∧ Surjective p ∧ nnNormal L.X ∧ m ≫ p = L.p ∧
          IsProjective m ∧ Surjective m ∧ 0 < topologicalKrullDim L.X :=
  resolve_node e pos hs (node_finite_at_place ρ C hn hd e)

end Positive.Whole.Split52
end
