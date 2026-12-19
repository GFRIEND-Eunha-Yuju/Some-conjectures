import TestSplit53Local

/-! # Ordinary resolution and the arithmetic ideal selection problem

The first two properties in the criterion are available unconditionally over
any characteristic-zero field. The last property is needed only for *one*
choice of ideal; it is not asserted for arbitrary ordinary resolutions. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive Positive.Active Positive.Whole Positive.TheoremSix Q478.Res.Glue
open Positive.Whole.IsolatedCentre Q478.Cover OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
open AtlasAction AtlasAction.ArithmeticStage
variable {Z M S : Scheme.{0}} {k : Type} [Field k]

private theorem smooth_canonical_blowup {z : Z ⟶ Sp k} {p : M ⟶ Z}
    [Smooth (p ≫ z)] {I : Z.IdealSheafData} (b : I.IsBlowup p) : Smooth (I.π ≫ z) := by
  let g := b.lift I.π I.isBlowup_π.isCartier
  have e : g ≫ p = I.π := b.lift_fac ..
  have := b.isIso I.isBlowup_π g e
  rw [← e,Category.assoc]
  infer_instance

/-- Ordinary resolution as a *single* blowup, without irreducibility,
    normality, a dimension bound, or a field extension. -/
theorem exists_smooth_blowup [CharZero k] [AlgebraicGeometry.IsReduced Z] [IsAffine Z]
    (z : Z ⟶ Sp k) [LocallyOfFiniteType z] :
    ∃ I : Z.IdealSheafData, (I.comap z.smoothLocus.ι).IsCartier ∧ Smooth (I.π ≫ z) := by
  have := LocallyOfFiniteType.isLocallyNoetherian z
  have : IsQuasiProjective z := IsQuasiProjective.of_affine _
  let O := z.smoothLocus
  have hs : Smooth (O.ι ≫ z) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  have hd : DenseRange O.ι := by rw [DenseRange,O.range_ι]; exact z.dense_smoothLocus_of_perfectField
  obtain ⟨P,p,hp,_⟩ := resolve_open O.ι z hs hd
  have := hp.projective
  have : Smooth (p ≫ z) := by rw [hp.over]; infer_instance
  have := Smooth.isReduced (p ≫ z)
  have : IsIso (p ∣_ O) := by
    have h := (isIso_iff_range_subset_isoLocus hp.isPullback).mp (by infer_instance)
    rw [O.range_ι] at h
    exact isIso_restrict_iff.mpr h
  have dp : Dense ((p ⁻¹ᵁ O : P.Y.Opens) : Set P.Y) := by
    apply P.dense.mono
    rintro _ ⟨x,rfl⟩
    change (P.j ≫ p) x ∈ O
    rw [hp.comm]; exact x.property
  obtain ⟨I,_,c,b⟩ := modification_blowup p z.dense_smoothLocus_of_perfectField dp
  exact ⟨I,c,smooth_canonical_blowup (z := z) b⟩

variable {D : Atlas S} [GroupoidLaws D] {a : Z ⟶ D.U}
  {K : IntermediateField ℚ ℂ} {z : Z ⟶ Sp K} [LocallyOfFiniteType z]

omit [GroupoidLaws D] [LocallyOfFiniteType z] in
private theorem arrow_cartier_canonical (A : AtlasAction D a z) {p : M ⟶ Z}
    {I : Z.IdealSheafData} (b : I.IsBlowup p)
    (c : (I.comap (actionPullbackMap D.t a p rfl ≫ A.act)).IsCartier) :
    (I.comap (actionPullbackMap D.t a I.π rfl ≫ A.act)).IsCartier := by
  let g := b.lift I.π I.isBlowup_π.isCartier
  have e : g ≫ p = I.π := b.lift_fac ..
  have := b.isIso I.isBlowup_π g e
  have ep : g ≫ p ≫ a = I.π ≫ a := by rw [← Category.assoc,e]
  let w := actionPullbackMap D.t (p ≫ a) g ep
  have : Flat w := MorphismProperty.of_isPullback (P := @Flat)
    (actionPullbackMap_square D.t (p ≫ a) g ep).flip inferInstance
  have ew : w ≫ actionPullbackMap D.t a p rfl = actionPullbackMap D.t a I.π rfl := by
    apply pullback.hom_ext
    · rw [Category.assoc,actionPullbackMap_fst,actionPullbackMap_fst,actionPullbackMap_fst]
    · rw [Category.assoc,actionPullbackMap_snd,actionPullbackMap_snd_assoc,e,actionPullbackMap_snd]
  rw [← ew,Category.assoc,comap_comp]
  exact c.comap w

/-- Exact arithmetic obstruction. No resolution, lift, comparison, action on a
    modification, or extension data are quantified on the right hand side. -/
theorem smooth_stage_iff_ideal [AlgebraicGeometry.IsReduced Z] [IsAffine Z]
    (A : AtlasAction D a z) :
    (∃ L : ArithmeticStage A, Smooth (L.p ≫ z) ∧ nnNormal L.X) ↔
    ∃ I : Z.IdealSheafData, (I.comap z.smoothLocus.ι).IsCartier ∧ Smooth (I.π ≫ z) ∧
      ∀ x ∈ closedPoints (pullback D.t (I.π ≫ a) : Scheme.{0}),
        (pullback.snd D.t (I.π ≫ a) ≫ I.π) x ∉ z.smoothLocus →
        ∃ t, (I.comap (actionPullbackMap D.t a I.π rfl ≫ A.act)).stalk x = Ideal.span {t} := by
  have := LocallyOfFiniteType.isLocallyNoetherian z
  have : IsQuasiProjective z := IsQuasiProjective.of_affine _
  have hd := z.dense_smoothLocus_of_perfectField
  constructor
  · rintro ⟨L,sm,_⟩
    have := IsProjective.isProper L.p
    have := Smooth.isReduced (L.p ≫ z)
    obtain ⟨I,_,c,b⟩ := modification_blowup L.p hd L.dense
    have he : (I.comap (actionPullbackMap D.t a L.p rfl ≫ A.act)).IsCartier := by
      have := L.B.source_etale
      rw [Equivariant.operator L.eqv rfl,comap_comp]
      exact b.isCartier.comap _
    have hc := arrow_cartier_canonical A b he
    refine ⟨I,c,smooth_canonical_blowup (z := z) b,fun x _ _ ↦ ?_⟩
    obtain ⟨t,_,e⟩ := hc.principal x
    exact ⟨t,e⟩
  rintro ⟨I,c,sm,h⟩
  have := I.isBlowup_π.isProjective (fg I) z
  have := IsProjective.isProper I.π
  have := Incidence49.blowup_isIso_on c
  have d : Dense ((I.π ⁻¹ᵁ z.smoothLocus : I.blowup.Opens) : Set I.blowup) := lift_dense I.isBlowup_π hd
  obtain ⟨B,e,_⟩ := (action_iff_closed_generators A A.smooth_saturated d c I.isBlowup_π).mpr h
  exact (smooth_stage_iff A).mpr ⟨_,I.π,inferInstance,sm,inferInstance,d,B.act,(e.operator rfl).symm⟩

end Positive.Whole.Split53
end
