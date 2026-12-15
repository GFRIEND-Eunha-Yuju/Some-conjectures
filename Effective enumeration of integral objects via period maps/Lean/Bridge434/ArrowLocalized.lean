import ArrowPrime

namespace Q478.External

/-- Only integrality over the open base is needed. Clear a power of d
    before testing integrality at q, where d is a unit. -/
theorem arrow_prime_below_away {R S B F : Type} [CommRing R] [CommRing S]
    [CommRing B] [Field F] [Algebra R S] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] [Module.Flat S B] [Algebra.EssFiniteType R B]
    (q : Ideal S) [q.IsPrime] (d : R) (hd : algebraMap R S d ∉ q)
    {R' : Type} [CommRing R'] [Algebra R R'] [IsLocalization.Away d R']
    [Algebra R' B] [IsScalarTower R R' B] [Algebra.IsIntegral R' B]
    [IsDomain (Localization.AtPrime q)] [Algebra S F] [Algebra R F]
    [IsScalarTower R S F] [Algebra (Localization.AtPrime q) F]
    [IsScalarTower S (Localization.AtPrime q) F]
    [IsIntegrallyClosedIn (Localization.AtPrime q) F]
    (f : B →ₐ[S] F)
    (hu : ∀ (r : Ideal B) [r.IsPrime], r.LiesOver q → Algebra.IsUnramifiedAt R r) :
    q.ramificationIdx R = 1 := by
  have hinj := IsIntegralClosure.algebraMap_injective
    (Localization.AtPrime q) (Localization.AtPrime q) F
  have lift : ∀ b : B, ∃ x : Localization.AtPrime q,
      algebraMap (Localization.AtPrime q) F x = f b := by
    intro b
    obtain ⟨⟨m, n, hn⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Submonoid.powers d) b (Algebra.IsIntegral.isIntegral (R := R') b)
    change IsIntegral R (m • b) at hm
    rw [Algebra.smul_def] at hm
    have hi : IsIntegral S (f (algebraMap R B m * b)) :=
      (hm.map (f.restrictScalars R)).tower_top
    rw [map_mul, IsScalarTower.algebraMap_apply R S B, f.commutes] at hi
    have ht : IsIntegral (Localization.AtPrime q)
        (algebraMap S F (algebraMap R S m) * f b) := hi.tower_top
    have hunit : IsUnit (algebraMap S (Localization.AtPrime q) (algebraMap R S m)) := by
      rw [← hn, map_pow, map_pow]
      exact (IsLocalization.map_units (Localization.AtPrime q)
        (⟨algebraMap R S d, hd⟩ : q.primeCompl)).pow n
    obtain ⟨u, hu'⟩ := hunit
    apply IsIntegrallyClosedIn.isIntegral_iff.mp
    rw [IsScalarTower.algebraMap_apply S (Localization.AtPrime q) F, ← hu', mul_comm] at ht
    exact IsIntegral.of_mul_unit (y := algebraMap (Localization.AtPrime q) F (↑u : Localization.AtPrime q)) (r := (↑(u⁻¹) : Localization.AtPrime q))
      (by rw [← map_mul, Units.inv_mul, map_one]) ht
  choose g hg using lift
  let φ : B →ₐ[S] Localization.AtPrime q :=
    { toFun := g
      map_zero' := hinj (by rw [hg, map_zero, map_zero])
      map_one' := hinj (by rw [hg, map_one, map_one])
      map_add' := fun a b => hinj (by rw [hg, map_add, map_add, hg, hg])
      map_mul' := fun a b => hinj (by rw [hg, map_mul, map_mul, hg, hg])
      commutes' := fun s => hinj (by
        rw [hg, f.commutes, IsScalarTower.algebraMap_apply S (Localization.AtPrime q) F]) }
  exact arrow_prime_below q φ hu

#print axioms arrow_prime_below_away
end Q478.External

