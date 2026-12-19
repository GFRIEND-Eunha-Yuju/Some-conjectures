import TestDiscrepancy56Residue

/-! Controlling the actual Stein algebra by the generic degree. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory Set Polynomial
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 400000

section Finite
variable {Y Z : Scheme.{0}} [IsIntegral Y] [IsIntegral Z]

/-- Use the actual field pullback of SectionFields, as opposed to an unspecified
algebra structure on the two function fields. -/
lemma finite_fields (p : Z ⟶ Y) [IsFinite p] [IsDominant p]
    (hn : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)) :
    letI := (functionFieldPullback p).toAlgebra
    Module.Finite Y.functionField Z.functionField := by
  obtain ⟨U, hu, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint Y ∈ (⊤ : Y.Opens) from trivial)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  let R := Γ(Y, U)
  let S := Γ(Z, p ⁻¹ᵁ U)
  let K := Y.functionField
  let L := Z.functionField
  let := (functionFieldPullback p).toAlgebra
  let := (p.app U).hom.toAlgebra
  let : Algebra R L := ((functionFieldPullback p).comp (Y.germToFunctionField U).hom).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq' (RingHom.ext
    (functionFieldPullback_germ p U))
  have : IsFractionRing R K := functionField_isFractionRing_of_isAffineOpen Y U hu
  have : IsFractionRing S L := functionField_isFractionRing_of_isAffineOpen Z _ (hu.preimage p)
  have : Module.Finite R S := p.finite_app U hu
  have : IsIntegrallyClosed S := integrallyClosed_affine_sections Z hn _ (hu.preimage p)
  have : IsIntegralClosure S R L := IsIntegralClosure.of_isIntegrallyClosed _ _ _
  have : Algebra.IsAlgebraic K L := isAlgebraic_of_isFractionRing R S K L
  have := IsIntegralClosure.isLocalization R K L S
  exact Module.Finite.of_isLocalization R S (nonZeroDivisors R)

/-- Number of sheets measured at the generic point. -/
def sheetDegree (p : Z ⟶ Y) [Etale p] : ℕ :=
  letI := dominant p
  letI := (functionFieldPullback p).toAlgebra
  Module.finrank Y.functionField Z.functionField

end Finite

section Generic
variable {A B K L : Type} [CommRing A] [CommRing B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsDomain A] [IsDomain B]
    [Algebra K L] [Module.Finite K L] [CharZero K] [IsNoetherianRing A]

/-- Integral over the normal base and embedded in a finite field extension:
finiteness by the trace bound, and a monic equation of controlled degree. -/
theorem finite_equations (i : A →+* B) (hi : i.IsIntegral) (j : B →+* L)
    (hj : Function.Injective j) (hij : ∀ a, j (i a) = algebraMap K L (algebraMap A K a)) :
    letI := i.toAlgebra
    i.Finite ∧ ∀ t : B, ∃ P : A[X], P.Monic ∧ P.natDegree ≤ Module.finrank K L ∧
      aeval t P = 0 := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a ↦ (hij a).symm)
  constructor
  · have := IsIntegralClosure.finite A K L (integralClosure A L)
    let φ := IsScalarTower.toAlgHom A B L
    let ψ := φ.codRestrict (integralClosure A L) (fun b ↦
      (show _root_.IsIntegral A b from hi b).map φ)
    exact Module.Finite.of_injective ψ.toLinearMap fun _ _ h ↦ hj (congrArg Subtype.val h)
  · intro t
    have ht : _root_.IsIntegral A t := hi t
    refine ⟨minpoly A t, minpoly.monic ht, ?_, minpoly.aeval A t⟩
    rw [← (minpoly.monic ht).natDegree_map (algebraMap A K),
      ← minpoly.isIntegrallyClosed_eq_field_fractions K L ht]
    exact minpoly.natDegree_le _
end Generic

variable {X : ComplexVariety} [IsAffine X.scheme] (hX : X.IsNormal)
    (Y : BirationalModel X) [Smooth Y.variety.structural]
    {Z : Scheme.{0}} [IsIntegral Z] (p : Z ⟶ Y.variety.scheme) [IsFinite p] [Etale p]

open OAI.NumberTheory.Vojta.Geometry in
include hX in
theorem stein_finite_equations :
    let g := p ≫ Y.morphism
    letI := g.appTop.hom.toAlgebra
    g.appTop.hom.Finite ∧ ∀ t : Γ(Z, ⊤), ∃ P : (Γ(X.scheme, ⊤))[X],
      P.Monic ∧ P.natDegree ≤ sheetDegree p ∧ aeval t P = 0 := by
  have := Y.proper
  have := dominant p
  let g := p ≫ Y.morphism
  let R := Γ(X.scheme, ⊤)
  let K := Y.variety.scheme.functionField
  let α := (functionFieldPullback Y.morphism).comp (X.scheme.germToFunctionField ⊤).hom
  let : Algebra R K := α.toAlgebra
  have : IsIntegrallyClosed R := integrallyClosed_affine_sections X.scheme hX _ (isAffineOpen_top _)
  have : IsFractionRing R X.scheme.functionField :=
    functionField_isFractionRing_of_isAffineOpen X.scheme _ (isAffineOpen_top _)
  have : IsFractionRing R K := by
    let e : X.scheme.functionField ≃ₐ[R] K :=
      { Y.fieldEquiv.toRingEquiv with
        commutes' := fun a ↦ DFunLike.congr_fun Y.induced (X.scheme.germToFunctionField ⊤ a) }
    exact IsFractionRing.of_algEquiv e
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian (X := X.scheme) ⟨⊤, isAffineOpen_top X.scheme⟩
  have : CharZero K := Algebra.charZero_of_charZero ℂ K
  let := (functionFieldPullback p).toAlgebra
  have : Module.Finite K Z.functionField := finite_fields p
    (fun z ↦ normal_of_smooth (p ≫ Y.variety.structural) z)
  refine finite_equations (K := K) g.appTop.hom (isIntegral_appTop_of_universallyClosed g)
    (Z.germToFunctionField ⊤).hom (Z.germToFunctionField_injective _) ?_
  intro a
  change _ = functionFieldPullback p (functionFieldPullback Y.morphism
    (X.scheme.germToFunctionField ⊤ a))
  rw [functionFieldPullback_germ, functionFieldPullback_germ]
  rfl

#print axioms finite_fields
#print axioms finite_equations
#print axioms stein_finite_equations
end Q478.Discrepancy56
