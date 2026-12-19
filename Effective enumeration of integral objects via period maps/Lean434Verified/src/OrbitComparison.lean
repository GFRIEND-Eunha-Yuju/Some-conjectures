import OrbitAffine
import OrbitTarget
import GroupoidOrbit

/-! # Affine finite-source comparison over the complex numbers -/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive Positive.PathGeneration
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open GroupoidInvariant

/-- The invariant quotient, viewed as a separated complex scheme of finite
type. The factorization of the structure map comes from the equalizer. -/
theorem affine_orbit_comparison (B : Atlas (Sp ℂ)) [GroupoidLaws B] [IsAffine B.U]
    [IsFinite B.s] [IsSFT B.p] :
    ∃ (Z : SchFT ℂ) (f : B.U ⟶ Z.X), f ≫ Z.π = B.p ∧ B.s ≫ f = B.t ≫ f ∧
      ∀ x y : Sp ℂ ⟶ B.U, x ≫ f = y ≫ f → ∃ r, r ≫ B.s = x ∧ r ≫ B.t = y := by
  let d := canonical B
  obtain ⟨π,hπ,_⟩ := d.desc_affine B.p B.over
  have := d.isSFT_target π hπ
  exact ⟨⟨_,π⟩,d.quotientMap,hπ,d.quotient_eq,complex_orbits B⟩

/-- No invariant map needs to be given on the complement. -/
theorem LocalSeparation.of_finite_source {A : Atlas (Sp ℂ)} [GroupoidLaws A]
    {J : ComplexAtlas A} (hp : J.base = A.p) (V : A.U.Opens)
    (hn : (V : Set A.U).Nonempty) (ha : IsAffineOpen V) (hs : A.s ⁻¹ᵁ V = A.t ⁻¹ᵁ V)
    (hf : IsFinite (A.s ∣_ V)) : LocalSeparation J :=
  .of_affine_open hp V hn ha hs hf affine_orbit_comparison

#print axioms affine_orbit_comparison
#print axioms LocalSeparation.of_finite_source
end Positive.Active
end
