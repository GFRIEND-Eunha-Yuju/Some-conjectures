import Q473.CountBridge.SchemeHeightDirect

/-! The canonical structure map on a homogeneous quotient has the required
action on all coordinate charts. -/

noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Q473.Height
namespace Q473.CountBridge
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {k D : Type} [Field k] (I : Ideal (MvPolynomial D k))
    [GradedRing (quotientPieces I)]

def quotientConstants : k →+* ↥(quotientPieces I 0) where
  toFun c := ⟨Ideal.Quotient.mkₐ k I (MvPolynomial.C c),
    quotientPieces_mem I (MvPolynomial.isHomogeneous_C (σ := D) c)⟩
  map_zero' := Subtype.ext (by change Ideal.Quotient.mkₐ k I (MvPolynomial.C 0) = 0; simp)
  map_one' := Subtype.ext (by change Ideal.Quotient.mkₐ k I (MvPolynomial.C 1) = 1; simp)
  map_mul' c d := Subtype.ext (by
    change Ideal.Quotient.mkₐ k I (MvPolynomial.C (c*d)) = Ideal.Quotient.mkₐ k I
      (MvPolynomial.C c) * Ideal.Quotient.mkₐ k I (MvPolynomial.C d)
    rw [map_mul, map_mul])
  map_add' c d := Subtype.ext (by
    change Ideal.Quotient.mkₐ k I (MvPolynomial.C (c+d)) = Ideal.Quotient.mkₐ k I
      (MvPolynomial.C c) + Ideal.Quotient.mkₐ k I (MvPolynomial.C d)
    rw [map_add, map_add])

def quotientStructure : Proj (quotientPieces I) ⟶ ptSpec k :=
  Proj.toSpecZero (quotientPieces I) ≫ Spec.map (CommRingCat.ofHom (quotientConstants I))

set_option backward.isDefEq.respectTransparency false in
theorem spec_sectionScalar {X : Scheme.{0}} (z : X ⟶ ptSpec k) (U : X.Opens) :
    U.toSpecΓ ≫ Spec.map (SchemePoints.sectionScalar z U) = U.ι ≫ z := by
  simp only [SchemePoints.sectionScalar, Spec.map_comp, Category.assoc,
    Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc, ← Scheme.toSpecΓ_naturality_assoc]
  rw [← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem quotientStructure_scalars : CorrectScalars I (quotientStructure I) := by
  intro i c
  let U := coordinateOpen I i
  let b := Proj.basicOpenIsoAway (quotientPieces I) _
    (quotientPieces_mem I (MvPolynomial.isHomogeneous_X k i)) one_pos
  let e := Proj.basicOpenIsoSpec (quotientPieces I) _
    (quotientPieces_mem I (MvPolynomial.isHomogeneous_X k i)) one_pos
  have he : e.hom = U.toSpecΓ ≫ Spec.map b.hom := rfl
  have hi : e.inv ≫ U.toSpecΓ = Spec.map b.inv := by
    rw [Iso.inv_comp_eq, he, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
      Spec.map_id, Category.comp_id]
  have h : SchemePoints.sectionScalar (quotientStructure I) U ≫ b.inv =
      CommRingCat.ofHom (quotientConstants I) ≫
        CommRingCat.ofHom (fromZeroRingHom (quotientPieces I)
          (Submonoid.powers (Ideal.Quotient.mkₐ k I (MvPolynomial.X i)))) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ← hi, Category.assoc, spec_sectionScalar,
      ← Category.assoc, quotientStructure, ← Category.assoc]
    exact congrArg (fun l => l ≫ Spec.map (CommRingCat.ofHom (quotientConstants I)))
      (Proj.awayι_toSpecZero (quotientPieces I) _
        (quotientPieces_mem I (MvPolynomial.isHomogeneous_X k i)) one_pos)
  exact congrArg (fun l : CommRingCat.of k ⟶ CommRingCat.of
    (Away (quotientPieces I) (Ideal.Quotient.mkₐ k I (MvPolynomial.X i))) => (l.hom c).val) h

theorem not_dense_canonical_quotient [NumberField k] [Fintype D] [Nonempty D]
    (external : Atlas.RelativeJacobianBound
      (fun K _ _ => (canonicalPlaces K).generatedJacobianData))
    (hilbert : ProjectiveHyperplaneTheorems)
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule D k))
    (g : SmoothGeneralType (quotientStructure I)) :
    ¬ Dense (sectionPoints (quotientStructure I)) := by
  let : IsIntegral _ := g.integral
  exact not_dense_quotient_of_hilbert I external hilbert _ hI (quotientStructure_scalars I) g

end Q473.CountBridge
