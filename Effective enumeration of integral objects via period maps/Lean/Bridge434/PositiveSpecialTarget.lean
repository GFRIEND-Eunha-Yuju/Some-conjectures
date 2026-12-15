import PositiveComponentPoint
import PositiveFiberComponent
import PositiveComponentDimension
import PositiveFlatComplex
import PositiveDenseFamily

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 3200
set_option backward.isDefEq.respectTransparency false

theorem special_target {A : Subalgebra qbar ℂ} [Algebra.FiniteType qbar A]
    {Y X : Scheme.{0}} {p : Y ⟶ Sp A} [Smooth p] [IsProjective p]
    {b : X ⟶ Y} {π : X ⟶ Sp ℂ} [Smooth π] [IsIntegral X]
    (sq : IsPullback b π p (Sp.map A.val.toRingHom))
    (hd : 0 < topologicalKrullDim X) (hb : Big (canonical π))
    (U : Y.Opens) (hu : (U : Set Y).Nonempty) :
    ∃ z : Sp qbar ⟶ Sp A, z ≫ Sp.map (algebraMap qbar A) = 𝟙 _ ∧
      ∀ {Z : Scheme.{0}} {c : Z ⟶ Y} {ρ : Z ⟶ Sp qbar} [Smooth ρ],
      IsPullback c ρ p z →
      ∃ W : Z.Opens, IsClosedImmersion W.ι ∧ IsIntegral W.toScheme ∧
        GeometricallyIrreducible (W.ι ≫ ρ) ∧ IsProjective (W.ι ≫ ρ) ∧
        0 < topologicalKrullDim W.toScheme ∧ Big (canonical (W.ι ≫ ρ)) ∧
        (((W.ι ≫ c) ⁻¹ᵁ U : W.toScheme.Opens) : Set W.toScheme).Nonempty := by
  have := dominant_complex A
  have := dense_family sq
  have ht := family_big sq (flat_complex A) hb
  obtain ⟨z,hz,h⟩ := special_component_point p ht U hu
  refine ⟨z,hz,?_⟩
  intro Z c ρ hs sz
  have : IsProjective ρ := MorphismProperty.of_isPullback sz (by infer_instance)
  obtain ⟨x,hx,hb'⟩ := h sz
  obtain ⟨W,hw,hc,hi,hg,hp⟩ := fiber_component ρ x
  refine ⟨W,hc,hi,hg,hp,?_,hb' W hw hc,⟨x,hw⟩,hx⟩
  rwa [← component_dimension sq sz W]

#print axioms special_target
end Positive
