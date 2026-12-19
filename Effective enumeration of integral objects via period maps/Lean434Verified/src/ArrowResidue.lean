import RelativeArrowField

open NumberField Bridge434.Inertia
namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 3600000

/-- Compare a coordinate and its inertia translate using a common denominator.
No action on the localization needs to be chosen. -/
theorem residue_of_translate {K E D : Type} [Field K] [Field E] [Algebra K E]
    [NumberField K] [NumberField E] [CommRing D] [IsLocalRing D]
    [Algebra (𝓞 E) D] [Algebra D E] [IsScalarTower (𝓞 E) D E]
    [IsIntegrallyClosedIn D E] (w : Ideal (𝓞 E)) [w.IsPrime]
    [IsLocalization.AtPrime D w] (σ : Gal(E/K)) (hσ : σ ∈ w.inertia Gal(E/K))
    (x y : D) (hy : algebraMap D E y = σ (algebraMap D E x)) :
    IsLocalRing.residue D y = IsLocalRing.residue D x := by
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj w.primeCompl x
  change x * algebraMap (𝓞 E) D s.val = algebraMap (𝓞 E) D a at hx
  let e := RingOfIntegers.mapAlgEquiv σ
  have he (b : 𝓞 E) :
      IsLocalRing.residue D (algebraMap (𝓞 E) D (e b)) =
      IsLocalRing.residue D (algebraMap (𝓞 E) D b) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff D w _).mpr ((Ideal.mem_inertia.mp hσ) b)
  have ht : y * algebraMap (𝓞 E) D (e s.val) = algebraMap (𝓞 E) D (e a) := by
    apply IsIntegralClosure.algebraMap_injective D D E
    rw [map_mul, hy, ← IsScalarTower.algebraMap_apply (𝓞 E) D E,
      ← IsScalarTower.algebraMap_apply (𝓞 E) D E]
    have hu := congrArg (algebraMap D E) hx
    rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 E) D E,
      ← IsScalarTower.algebraMap_apply (𝓞 E) D E] at hu
    change σ (algebraMap D E x) * σ (s.val : E) = σ (a : E)
    rw [← map_mul]
    exact congrArg σ hu
  have hm := congrArg (IsLocalRing.residue D) ht
  rw [map_mul, he, he] at hm
  apply mul_right_cancel₀ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr
    (IsLocalization.map_units D s))
  rw [hm, ← map_mul, hx]

#print axioms residue_of_translate
end Q478.External

