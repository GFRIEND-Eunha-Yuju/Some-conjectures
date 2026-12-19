import ArrowBelow
import RelativeArrowInertia

namespace Q478.External

variable {R S B : Type} [CommRing S] [CommRing B] [Algebra S B]

/-- Contract the closed point of Spec S_q along the given local section. -/
theorem arrow_prime_over (q : Ideal S) [q.IsPrime]
    (φ : B →ₐ[S] Localization.AtPrime q) :
    ∃ r : Ideal B, r.IsPrime ∧ r.LiesOver q := by
  letI : (IsLocalRing.maximalIdeal (Localization.AtPrime q)).LiesOver q :=
    IsLocalization.AtPrime.liesOver_maximalIdeal (Localization.AtPrime q) q inferInstance
  exact ⟨(IsLocalRing.maximalIdeal (Localization.AtPrime q)).comap φ,
    inferInstance, Ideal.comap_liesOver _ q φ⟩

variable [CommRing R] [Algebra R S] [Algebra R B] [IsScalarTower R S B]
    [Module.Flat S B] [Algebra.EssFiniteType R B]

theorem arrow_prime_below (q : Ideal S) [q.IsPrime]
    (φ : B →ₐ[S] Localization.AtPrime q)
    (hu : ∀ (r : Ideal B) [r.IsPrime], r.LiesOver q → Algebra.IsUnramifiedAt R r) :
    q.ramificationIdx R = 1 := by
  obtain ⟨r, hr, ho⟩ := arrow_prime_over q φ
  letI : Algebra.IsUnramifiedAt R r := hu r ho
  exact unramified_below_cover q r

/-- For finite B/S, a generic arrow with values in a field in which S_q
    is integrally closed supplies the local section used above. -/
theorem arrow_prime_below_generic (q : Ideal S) [q.IsPrime] [Module.Finite S B]
    [IsDomain (Localization.AtPrime q)] {F : Type} [Field F]
    [Algebra S F] [Algebra (Localization.AtPrime q) F]
    [IsScalarTower S (Localization.AtPrime q) F]
    [IsIntegrallyClosedIn (Localization.AtPrime q) F] (f : B →ₐ[S] F)
    (hu : ∀ (r : Ideal B) [r.IsPrime], r.LiesOver q → Algebra.IsUnramifiedAt R r) :
    q.ramificationIdx R = 1 := by
  obtain ⟨φ, _, _⟩ := relative_integral_arrow_lift (D := Localization.AtPrime q) f
  exact arrow_prime_below q φ hu

#print axioms arrow_prime_over
#print axioms arrow_prime_below
#print axioms arrow_prime_below_generic
end Q478.External


