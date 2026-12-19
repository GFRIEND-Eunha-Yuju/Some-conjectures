import TestDiscrepancy56Degree
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import OAI.NumberTheory.Transcendence.Geo.An.Basic

/-! From the actual `SectionFields.functionFieldPullback` to every complex fibre.
The rank of the finite flat algebra on an affine neighbourhood is computed on both
fraction fields and on the residue fibre. No smoothness or choice of resolution needed. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory
open OAI.RelativeDenominators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 400000

variable {Z Y : Scheme.{0}} [IsIntegral Y] [IsIntegral Z]
    (p : Z ⟶ Y) [IsFinite p] [Etale p]

/-- Fraction-ring computation using the scalar towers induced by `p` on this chart. -/
lemma sheetDegree_affine (U : Y.Opens) [Nonempty U] (hu : IsAffineOpen U) :
    letI := (p.app U).hom.toAlgebra
    sheetDegree p = Module.finrank Γ(Y, U) Γ(Z, p ⁻¹ᵁ U) := by
  have := dominant p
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
  exact IsFractionRing.finrank_eq R K S L

/-- The local rank of the map at *any* scheme point is its generic degree. -/
theorem sheetDegree_eq_finrank (y : Y) : sheetDegree p = p.finrank y := by
  obtain ⟨U, hu, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (⊤ : Y.Opens) from trivial)
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  have hv := hu.preimage p
  have sq : IsPullback (Spec.map (p.app U)) hv.fromSpec hu.fromSpec p := by
    apply IsOpenImmersion.isPullback
    · rw [p.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec p hu hv]
    · simp
  let R := Γ(Y, U)
  let S := Γ(Z, p ⁻¹ᵁ U)
  let := (p.app U).hom.toAlgebra
  have : Module.Finite R S := p.finite_app U hu
  have : Module.Flat R S := by
    have h : (p.app U).hom.Flat := by
      rw [p.app_eq_appLE]
      exact p.flat_appLE hu hv le_rfl
    exact h
  let a := hu.primeIdealOf ⟨y, hy⟩
  calc
    sheetDegree p = Module.finrank R S := sheetDegree_affine p U hu
    _ = Module.rankAtStalk S a := by rw [Module.rankAtStalk_eq, Ideal.finrank_fiber_eq_finrank]
    _ = (Spec.map (p.app U)).finrank a := (Scheme.Hom.finrank_SpecMap_algebraMap R S a).symm
    _ = p.finrank (hu.fromSpec a) := Scheme.Hom.finrank_of_isPullback _ _ _ _ sq.flip a
    _ = p.finrank y := congrArg p.finrank (hu.fromSpec_primeIdealOf ⟨y, hy⟩)

/-- Equality for an arbitrary absolute complex point, in particular for `a.val` with
`a : π.An (Sp.pt (RingHom.id ℂ))`. The count is of points, not lengths. -/
theorem sheetDegree_eq_card_an (y : Y.pt ℂ) : sheetDegree p = Nat.card (p.An y) :=
  (sheetDegree_eq_finrank p y.support).trans
    (p.finrank_eq_card_pointsFiber y (fun x _ ↦ p.etaleAt x.support))

#check sheetDegree_eq_card_an
#print axioms sheetDegree_affine
#print axioms sheetDegree_eq_finrank
#print axioms sheetDegree_eq_card_an
end Q478.Discrepancy56
