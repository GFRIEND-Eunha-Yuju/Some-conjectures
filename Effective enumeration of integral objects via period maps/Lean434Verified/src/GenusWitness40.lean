import GenusNormalize40

/-! The modification in a certificate remains explicit, even after changing fields. -/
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
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {A : AtlasAction D α z} {b : Sp K ⟶ S}

/-- The modification map in the witness is literally `fromNormalization`,
not an arbitrary proper birational map. -/
def HasNormalizedCertificate (D : Atlas S) (α : Z ⟶ D.U) (z : Z ⟶ Sp K) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F)
    (ZF : Scheme.{0}) (u : ZF ⟶ Z) (π : ZF ⟶ Sp F)
    (_ : IsPullback u π z (Sp.map (IntermediateField.inclusion h).toRingHom))
    (_ : LocallyOfFiniteType π) (B : AtlasAction D (u ≫ α) π) (N : NormalModification B),
    N.O = π.smoothLocus ∧ FieldPatch N.action (N.O.ι.fromNormalization ⁻¹ᵁ N.O)

theorem HasNormalizedCertificate.forget (h : HasNormalizedCertificate D α z) :
    HasAtlasCertificate D α z := by
  obtain ⟨F,hF,k,X,u,π,sq,_,B,N,_,hN⟩ := h
  exact ⟨F,hF,k,X,u,π,sq,B,N.atlas_of_field hN⟩

variable [GroupoidLaws D] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
  [AlgebraicGeometry.IsReduced Z]

/-- Non-vacuity: form the normalization over the first field in the tower. -/
theorem NormalizedOverExtensions.witness (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] (H : NormalizedOverExtensions A) :
    HasNormalizedCertificate D α z := by
  obtain ⟨F,hF,k,h⟩ := H
  let t := Sp.map (IntermediateField.inclusion k).toRingHom
  have sq := IsPullback.of_hasPullback z t
  obtain ⟨ha,hπ,_⟩ := node_affine_finiteType_baseChange e sq
  have := node_isReduced_baseChange e sq
  have := mono_prod_lift_of_relative_closed e
  have := mono_prod_lift_baseChange α sq
  obtain ⟨N,hn⟩ := (A.baseChange sq).normal_modification
  exact ⟨F,hF,k,_,_,_,sq,hπ,_,N,hn,h F le_rfl sq N hn⟩

variable [NumberField K] [QuasiCompact D.t] [QuasiSeparated D.t]

/-- No condition on the dimension or action-connectedness of the node. -/
theorem normalized_of_window (e : z ≫ b = α ≫ D.p)
    [IsClosedImmersion (pullback.lift z α e)] (hs : NodeSaturated D α z)
    (window : ∀ [IsAffine Z] [LocallyOfFiniteType z] (A : AtlasAction D α z)
      (M : NormalModification A), M.O = z.smoothLocus → M.Complex) :
    HasNormalizedCertificate D α z := by
  have := node_isAffineHom e
  obtain ⟨ha,hft,_⟩ := node_affine_finiteType e
  have := mono_prod_lift_of_relative_closed e
  obtain ⟨A⟩ := atlasAction_of_saturated D α z (by
    intro P x y h₁ h₂
    apply (cancel_mono (prod.lift z α)).mp
    apply prod.hom_ext <;> simp only [Category.assoc, prod.lift_fst, prod.lift_snd,h₁,h₂]) hs
  obtain ⟨M,hm⟩ := A.normal_modification
  exact (M.normalized_descent hm (M.geometric_of_complex e (window A M hm))).witness e

end Positive.Whole
