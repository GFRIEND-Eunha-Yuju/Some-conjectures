import WholeJointDescent
import WholeNormalCriterion
import WholeModificationBase
import PositiveChartFinite

/-! # From the algebraic closure to the atlas certificate of Definition 3.1

The open on which the modification is an isomorphism is pulled back from
K. The smaller open on the cover, its map and the target are descended
simultaneously. This argument neither assumes a field of definition for
those data nor restricts the cover to the smaller open. -/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] NormalModification.qc
variable {S Z : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} {b : Sp K ⟶ S}
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {A : AtlasAction D α z} [NumberField K]

namespace NormalModification
variable (M : NormalModification A)
local notation "p" => M.O.ι.fromNormalization
local notation "N" => M.O.ι.normalization

/-- The geometric input is on the base change of the whole normalization.
Its action is determined by the action over K and the cartesian square. -/
def Geometric : Prop :=
  let s := IsPullback.of_hasPullback (p ≫ z) (jointBase K)
  GeometricPatch (M.action.baseChange s) (pullback.fst (p ≫ z) (jointBase K) ⁻¹ᵁ (p ⁻¹ᵁ M.O))

omit [NumberField K] in/-- Assemble a certificate at any extension carrying the descended patch.
The projection of the modification stays equivariant on all test schemes. -/
theorem assemble {F : IntermediateField ℚ ℂ} {t : Sp F ⟶ Sp K} {ZF NF : Scheme.{0}}
    {u : ZF ⟶ Z} {v : NF ⟶ N} {zF : ZF ⟶ Sp F} {pF : NF ⟶ ZF}
    (sz : IsPullback u zF z t) (sn : IsPullback v pF p u)
    {H : AtlasAction D (pF ≫ u ≫ α) (pF ≫ zF)}
    (hv : (H.compBase t).Equivariant M.action v) (h : FieldPatch H (v ⁻¹ᵁ (p ⁻¹ᵁ M.O))) :
    AtlasCertificate (A.baseChange sz) := by
  obtain ⟨hc,hp,hs,hd,hi⟩ := modification_baseChange_of_equivariant sz sn M.closed
    M.equivariant M.stable M.dense M.iso (A.baseChange_equivariant sz) hv
  obtain ⟨V,q,hq,he,hu,C,hC,U,hne,hU,hle,W,hsm,hint,hgi,e,hdim,hsec,g,hg,hInv,eg⟩ := h
  refine ⟨NF,pF,M.m,M.pos,v ≫ M.c,hc,H,hp,u ⁻¹ᵁ M.O,hs,hd,hi,
    V,q,hq,he,hu,C,hC,U,hU,hne,?_,W.X,W.π,hsm,hint,hgi,e,hdim,hsec,g,hg,?_,hInv⟩
  · rintro _ ⟨x,rfl⟩
    change (pF ≫ u) (q (U.ι x)) ∈ M.O
    rw [← sn.w]
    exact hle x.property
  · simpa only [Category.assoc] using eg

/-- No normalization comparison theorem is needed here: pull back the
specified modification rather than normalizing a second time. -/
theorem certificate_of_geometric [QuasiCompact D.t] [QuasiSeparated D.t]
    [QuasiCompact z] [QuasiSeparated z] [LocallyOfFiniteType z] (h : M.Geometric) :
    HasAtlasCertificate D α z := by
  have := M.finite
  have s := IsPullback.of_hasPullback (p ≫ z) (jointBase K)
  obtain ⟨F,hF,k,d⟩ := descend_geometric_patch s (M.action.baseChange_equivariant s)
    (p ⁻¹ᵁ M.O) h
  let t := Sp.map (IntermediateField.inclusion k).toRingHom
  let u := pullback.fst z t
  let pF := pullback.snd p u
  have sz := IsPullback.of_hasPullback z t
  have sn := IsPullback.of_hasPullback p u
  have e : pullback.fst p u ≫ p ≫ α = pF ≫ u ≫ α := by rw [← Category.assoc,sn.w,Category.assoc]
  obtain ⟨H,hv,hp⟩ := d F le_rfl (sn.paste_vert sz) e
  exact ⟨F,hF,k,_,_,_,sz,_,M.assemble sz sn hv hp⟩

end NormalModification

/-- Each node needs geometric data only over the algebraic closure. -/
def GeometricPatches (D : Atlas S) (b : Sp K ⟶ S) : Prop :=
  ∀ (Z : Scheme.{0}) (z : Z ⟶ Sp K) (α : Z ⟶ D.U) (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] [AlgebraicGeometry.IsReduced Z],
    0 < topologicalKrullDim Z → NodeSaturated D α z →
    ∀ [IsAffine Z] [LocallyOfFiniteType z] (A : AtlasAction D α z) (M : NormalModification A),
      M.O = z.smoothLocus → 0 < topologicalKrullDim M.O.ι.normalization → M.Geometric

theorem condition_of_geometric [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
    [QuasiCompact D.t] [QuasiSeparated D.t] (h : GeometricPatches D b) : CertificateCondition D b := by
  intro Z z α e hz hr hd hs
  have := node_isAffineHom e
  obtain ⟨ha,hft,_⟩ := node_affine_finiteType e
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨A⟩ := atlasAction_of_saturated D α z (by
    intro P x y h₁ h₂
    apply (cancel_mono (prod.lift z α)).mp
    apply prod.hom_ext <;> simp only [Category.assoc, prod.lift_fst, prod.lift_snd,h₁,h₂]) hs
  obtain ⟨M,hM⟩ := A.normal_modification
  have := M.finite
  have := M.onto
  exact M.certificate_of_geometric (h Z z α e hd hs A M hM
    (positive_of_dominant_finite M.O.ι.fromNormalization hd))

section Search
variable {s : List (𝓞 K)} {D : Atlas (placeOpen K s).toScheme}
  [GroupoidLaws D] {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) {b : Sp K ⟶ (placeOpen K s).toScheme}

include T in
theorem chart_condition_of_geometric (h : GeometricPatches D b) : CertificateCondition D b := by
  obtain ⟨ha,hft⟩ := node_projection_of_chart T
  have := chart_qc T
  have := chart_qs T
  exact condition_of_geometric h

theorem certificates_of_geometric (h : GeometricPatches D b) : Certificates T b :=
  certificates_of_condition T b (chart_condition_of_geometric T h)
end Search

#print axioms NormalModification.assemble
#print axioms NormalModification.certificate_of_geometric
#print axioms condition_of_geometric
#print axioms chart_condition_of_geometric
#print axioms certificates_of_geometric
end
end Positive.Whole
