import Mathlib.AlgebraicGeometry.ValuativeCriterion

open AlgebraicGeometry CategoryTheory
namespace Q478.External

theorem extend_generic_arrow {X Y : Scheme.{0}} (f : X ⟶ Y) [UniversallyClosed f]
    {D K : Type} [CommRing D] [IsDomain D] [ValuationRing D] [Field K]
    [Algebra D K] [IsFractionRing D K]
    (u : Spec (CommRingCat.of K) ⟶ X) (p : Spec (CommRingCat.of D) ⟶ Y)
    (h : u ≫ f = Spec.map (CommRingCat.ofHom (algebraMap D K)) ≫ p) :
    ∃ v : Spec (CommRingCat.of D) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap D K)) ≫ v = u ∧ v ≫ f = p := by
  have hf : UniversallyClosed f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hf
  let sq : ValuativeCommSq f := { R := D, K := K, i₁ := u, i₂ := p, commSq := ⟨h⟩ }
  haveI : sq.commSq.HasLift := hf.1 sq
  exact ⟨sq.commSq.lift, sq.commSq.fac_left, sq.commSq.fac_right⟩

#print axioms extend_generic_arrow
end Q478.External
