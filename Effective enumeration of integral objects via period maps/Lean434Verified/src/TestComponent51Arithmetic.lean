import TestComponent51Rigid
import TestProjective48Iteration
import WholeModificationBase
import WholeSmoothDescent
import WholeGeometricReduced
import TestIncidence49

/-! # Transport a comparison window to a modification over a number field

One ordinary morphism after extension of scalars suffices. It need not descend,
and the complex model receiving it is not asserted to descend either. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech Set
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive Positive.Active Positive.Whole Positive.TheoremSix
open Positive.TheoremSix.Isolated.Normal51
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.AtlasAction.ArithmeticStage

/-- The exceptional Cartier complement is schematically dense, not just dense.
This rules out nilpotent thickenings supported on the exceptional divisor. -/
theorem blowup_reduced {X Y : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    [IsLocallyNoetherian Y] {I : X.IdealSheafData} {q : Y ⟶ X} (h : I.IsBlowup q) :
    AlgebraicGeometry.IsReduced Y := by
  let O := I.support.compl
  let V := q ⁻¹ᵁ O
  have : IsSchemeTheoreticallyDominant V.ι := by
    have hc := Incidence49.cartier_complement h.isCartier
    rw [support_comap] at hc
    exact hc
  have := h.isIso_restrict O (fun _ hx ↦ hx)
  have : IsOpenImmersion (V.ι ≫ q) := by rw [← morphismRestrict_ι]; infer_instance
  have := isReduced_of_isOpenImmersion (V.ι ≫ q)
  exact IsSchemeTheoreticallyDominant.isReduced V.ι

variable {S Z X Y R : Scheme.{0}} {D : Atlas S} {K : IntermediateField ℚ ℂ}
  {a : Z ⟶ D.U} {z : Z ⟶ Sp K} [LocallyOfFiniteType z]
  {A : AtlasAction D a z} [GroupoidLaws D] [AlgebraicGeometry.IsReduced Z]

theorem tower_reduced [IsAffine Z] (A : AtlasAction D a z) (n : ℕ) :
    AlgebraicGeometry.IsReduced (tower A n).X := by
  induction n with
  | zero => exact (inferInstance : AlgebraicGeometry.IsReduced Z)
  | succ n ih =>
    have := IsProjective.isProper (tower A (n+1)).p
    have := LocallyOfFiniteType.isLocallyNoetherian ((tower A (n+1)).p ≫ z)
    exact blowup_reduced (tower A n).centre.isBlowup_π

variable [NumberField K] [QuasiCompact D.t] [QuasiSeparated D.t] [LocallyOfFiniteType D.p]
  [IsAffineHom z] {b : Sp K ⟶ S} {σ : K →+* ℂ} {u : X ⟶ Z} {π : X ⟶ Sp ℂ}
  [LocallyOfFiniteType π] {α : X ⟶ D.U} {C : AtlasAction D α π}
  {p : Y ⟶ X} {j : π.smoothLocus.toScheme ⟶ Y}

theorem certificate_of_refinement (M : ArithmeticStage A) [AlgebraicGeometry.IsReduced M.X]
    (e : z ≫ b = a ≫ D.p) (sz : IsPullback u π z (Sp.map σ))
    (hu : (C.compBase (Sp.map σ)).Equivariant A u)
    {v : R ⟶ M.X} {r : R ⟶ X} (sn : IsPullback v r M.p u)
    (F : Direct C π.smoothLocus p j) {f : R ⟶ F.N} (comm : f ≫ F.q = r)
    (hw : ComplexWindow F.H (F.q ⁻¹ᵁ π.smoothLocus)) : HasAtlasCertificate D a z := by
  have sc := sn.paste_vert sz
  have := IsProjective.isProper M.p
  have := isReduced_field_baseChange sc
  have eq : u ⁻¹ᵁ z.smoothLocus = π.smoothLocus := smoothLocus_field_pullback sz
  have he : v ⁻¹ᵁ (M.p ⁻¹ᵁ z.smoothLocus) = r ⁻¹ᵁ π.smoothLocus := by
    rw [← Scheme.Hom.comp_preimage,sn.w,Scheme.Hom.comp_preimage,eq]
  have hi := modification_isIso_baseChange sn M.iso
  rw [eq] at hi
  have hd := modification_dense_baseChange (O := M.p ⁻¹ᵁ z.smoothLocus) sc M.dense
  rw [he] at hd
  obtain ⟨B,⟨hv,hb⟩,_⟩ := Equivariant.existsUnique_baseChange_map M.eqv sz sn hu
  refine ProjectiveModel.certificate e M.p M.B M.eqv z.smoothLocus A.smooth_saturated
    z.dense_smoothLocus_of_perfectField M.iso sc hv ?_
  rw [he]
  exact F.refine_window hb hd comm hw

#print axioms blowup_reduced
#print axioms tower_reduced
#print axioms certificate_of_refinement
end Positive.Whole.AtlasAction.ArithmeticStage
end
