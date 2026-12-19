import GenusResidual40

/-! # Specialization on the normalization itself, over every sufficiently large field

The conclusion of Proposition 4.2 specifies the modification.  We retain
that information through specialization, including the action on the
normalization of the *new* node, not merely a projective cover of that node.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Whole
attribute [local instance] NormalModification.qc
variable {S Z : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S}
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {A : AtlasAction D α z}

/-- Keep the entire tower of Definition 3.1 on the specified normalization. -/
theorem NormalModification.atlas_of_field (M : NormalModification A)
    (h : FieldPatch M.action (M.O.ι.fromNormalization ⁻¹ᵁ M.O)) : AtlasCertificate A := by
  obtain ⟨V,q,hq,he,hu,C,hC,U,hne,hU,hle,W,hsm,hint,hgi,e,hdim,hsec,g,hg,hInv,eg⟩ := h
  refine ⟨_,_,M.m,M.pos,M.c,M.closed,M.action,M.equivariant,M.O,M.stable,M.dense,M.iso,
    V,q,hq,he,hu,C,hC,U,hU,hne,?_,W.X,W.π,hsm,hint,hgi,e,hdim,hsec,g,hg,?_,hInv⟩
  · rintro _ ⟨x,rfl⟩
    exact hle x.property
  · simpa only [Category.assoc] using eg

variable [GroupoidLaws D] [NumberField K] [LocallyOfFiniteType z]

/-- For every cartesian presentation over each number field above one finite
extension, **every** normalization over the smooth locus carries a field patch.
The finite étale map is onto the whole normalization. -/
def NormalizedOverExtensions (A : AtlasAction D α z) : Prop :=
  ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (k : K ≤ L),
    ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (l : L ≤ F)
      {ZF : Scheme.{0}} {u : ZF ⟶ Z} {π : ZF ⟶ Sp F}
      (sq : IsPullback u π z (Sp.map (IntermediateField.inclusion (k.trans l)).toRingHom))
      [LocallyOfFiniteType π] (N : NormalModification (A.baseChange sq)),
      N.O = π.smoothLocus → FieldPatch N.action (N.O.ι.fromNormalization ⁻¹ᵁ N.O)

/-- Identify the action obtained by specializing the complex cover with the
one on the actual normalization over F via equivariance and uniqueness. -/
theorem NormalModification.normalized_descent [QuasiCompact D.t] [QuasiSeparated D.t]
    [QuasiCompact z] [QuasiSeparated z] (M : NormalModification A) (hm : M.O = z.smoothLocus)
    (h : M.Geometric) : NormalizedOverExtensions A := by
  have := M.finite
  let p := M.O.ι.fromNormalization
  have s := IsPullback.of_hasPullback (p ≫ z) (jointBase K)
  obtain ⟨L,hL,k,d⟩ := descend_geometric_patch s (M.action.baseChange_equivariant s)
    (p ⁻¹ᵁ M.O) h
  refine ⟨L,hL,k,?_⟩
  intro F hF l ZF u π sq hπ N hn
  have ho : u ⁻¹ᵁ M.O = N.O := by rw [hm,hn,smoothLocus_field_pullback sq]
  obtain ⟨v,sn,st⟩ := normalization_open_fieldExtension sq ho
  let q := N.O.ι.fromNormalization
  have e : v ≫ p ≫ α = q ≫ u ≫ α := by rw [← Category.assoc,sn.w,Category.assoc]
  obtain ⟨H,hv,hp⟩ := d F l st e
  let t := Sp.map (IntermediateField.inclusion (k.trans l)).toRingHom
  have hu : ((A.baseChange sq).compBase t).Equivariant A u := A.baseChange_equivariant sq
  have hN : (N.action.compBase t).Equivariant M.action v :=
    M.comparison_equivariant N hu sn.w ho.ge
  have eq : H = N.action := by
    obtain ⟨B,_,uniq⟩ := AtlasAction.Equivariant.existsUnique_baseChange_map M.equivariant sq sn hu
    exact (uniq H ⟨hv,AtlasAction.Equivariant.baseChange_of_commSq M.equivariant sq sn.w hu hv⟩).trans
      (uniq N.action ⟨hN,N.equivariant⟩).symm
  dsimp only [p] at hp
  rw [eq,← Scheme.Hom.comp_preimage,sn.w,Scheme.Hom.comp_preimage,ho] at hp
  exact hp

end Positive.Whole
