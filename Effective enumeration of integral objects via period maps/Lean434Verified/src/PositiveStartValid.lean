import PositiveStart
import PositiveNode
open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace Positive
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 2600
set_option backward.isDefEq.respectTransparency false

theorem start_valid {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D] {U A B : Type}
    [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
    {d w k m : ℕ} (T : Chart D U A B d w k)
    (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (hi : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
    (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)
    (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin m)) (hval : Q.val = T.l) :
    Valid T b (startEqns Q) := by
  constructor
  · intro x hx
    obtain ⟨z, hz, _⟩ := (start_points_iff T b hi hb Q hval x).mp hx
    exact ⟨z.val, z.property, hz⟩
  · intro V a _ _ δ F
    apply (start_points_iff T b hi hb Q hval _).mpr
    refine ⟨⟨F.anchor, F.anchor_over⟩, rfl, ?_⟩
    intro z hz
    exact Subtype.ext (coordinates_injective T hz)

#print axioms start_valid
end Positive
