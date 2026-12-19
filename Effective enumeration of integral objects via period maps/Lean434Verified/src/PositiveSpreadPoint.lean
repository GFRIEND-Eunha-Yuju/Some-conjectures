import PositiveDenseAvoid

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem spread_point (A : Type) [CommRing A] [Algebra qbar A] [Algebra.FiniteType qbar A]
    (U : Set (Sp A)) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ z : Sp qbar ⟶ Sp A, z ≫ Sp.map (algebraMap qbar A) = 𝟙 _ ∧ z default ∈ U := by
  have : LocallyOfFiniteType (Sp.map (algebraMap qbar A)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨⟨p,hp⟩,hu⟩ := (Sp.map (algebraMap qbar A)).exists_geom_of_locallyClosed
    (K := qbar) ⟨𝟙 _⟩ hne ho.isLocallyClosed
  exact ⟨p.hom, congrArg Scheme.pt.hom hp, by rw [support_default]; exact hu⟩

#print axioms spread_point
end Positive
