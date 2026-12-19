import AffineFiniteShrink
import OrbitComparison

/-! # Smooth quotient windows for normal connected parts of an étale groupoid

Use the finite source on a saturated affine neighbourhood. Its affine invariant
quotient separates geometric orbits. Shrinking the comparison and restricting
the atlas back gives a window in the prescribed dense open of the original part.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive Positive.PathGeneration
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active

theorem localSeparation_of_affine {A : Atlas (Sp ℂ)} [GroupoidLaws A]
    {J : ComplexAtlas A} (hp : J.base = A.p) [IsAffine A.U] [Nonempty A.U] :
    LocalSeparation J := by
  obtain ⟨V,hne,ha,hs,hf⟩ := FiniteShrink.exists_saturated_affine_finite A
  exact LocalSeparation.of_finite_source hp V hne ha hs hf

/-- §4.2, construction of the smooth quasi-projective quotient window. -/
theorem openQuotients : OpenQuotients := by
  apply openQuotients_of_localSeparation
  intro A _ J hp _ _ hc
  have : Nonempty A.U := hc.1
  exact localSeparation_of_affine hp

#print axioms localSeparation_of_affine
#print axioms openQuotients
end Positive.Active
end
