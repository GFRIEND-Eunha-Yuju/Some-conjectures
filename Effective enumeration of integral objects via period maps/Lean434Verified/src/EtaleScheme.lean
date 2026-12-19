import EtaleLift
import Mathlib.AlgebraicGeometry.Morphisms.Etale

open AlgebraicGeometry CategoryTheory
namespace Q478.External

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem etale_scheme_section {D K : Type} [CommRing D] [IsDomain D] [IsLocalRing D]
    [IsIntegrallyClosed D] [Field K] [Algebra D K] [IsFractionRing D K] [IsAlgClosed K]
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of D)) [Etale f]
    (x : X) (hx : f x = IsLocalRing.closedPoint D) :
    ∃ s : Spec (CommRingCat.of D) ⟶ X, s ≫ f = 𝟙 _ ∧ s (IsLocalRing.closedPoint D) = x := by
  obtain ⟨S, i, hi, ⟨y, rfl⟩, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := x) (U := ⊤) (by simp)
  let φ := Spec.preimage (i ≫ f)
  have hφ : Spec.map φ = i ≫ f := Spec.map_preimage _
  letI : Algebra D S := φ.hom.toAlgebra
  haveI : Algebra.Etale D S := by
    have he : Etale (Spec.map φ) := by rw [hφ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp he
  let P : PrimeSpectrum S := y
  have hclosed : PrimeSpectrum.comap φ.hom P = IsLocalRing.closedPoint D := by
    change Spec.map φ y = _
    rw [hφ]
    exact hx
  haveI : P.asIdeal.LiesOver (IsLocalRing.maximalIdeal D) :=
    ⟨congrArg PrimeSpectrum.asIdeal hclosed.symm⟩
  obtain ⟨g, hg⟩ := etale_lift_at (D := D) (K := K) P.asIdeal
  let ψ : S ⟶ CommRingCat.of D := CommRingCat.ofHom g.toRingHom
  have hcomp : φ ≫ ψ = 𝟙 _ := by
    ext d
    exact g.commutes d
  refine ⟨Spec.map ψ ≫ i, ?_, ?_⟩
  · rw [Category.assoc, ← hφ, ← Spec.map_comp, hcomp, Spec.map_id]
  · have hy : Spec.map ψ (IsLocalRing.closedPoint D) = y := by
      change PrimeSpectrum.comap ψ.hom (IsLocalRing.closedPoint D) = P
      rw [← hclosed]
      apply PrimeSpectrum.ext
      ext z
      change algebraMap D S (g z) ∈ P.asIdeal ↔ z ∈ P.asIdeal
      constructor
      · intro hz
        simpa only [sub_sub_cancel] using P.asIdeal.sub_mem hz (hg z)
      · intro hz
        simpa only [sub_add_cancel] using P.asIdeal.add_mem (hg z) hz
    exact congrArg i hy

#print axioms etale_scheme_section
end Q478.External
