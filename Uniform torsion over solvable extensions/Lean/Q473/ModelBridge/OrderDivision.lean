import Q473.DepthBridge.FixedRational

/-! The rational division algebra of an order with integral left quasi-inverses. -/

namespace Q473.ModelBridge

/-- The rational algebra and the division ring give the same rational module. -/
private theorem finiteRatTransport {V : Type} [AddCommGroup V] {M N : Module ℚ V}
    (h : @FiniteDimensional ℚ V _ _ M) : @FiniteDimensional ℚ V _ _ N := by
  cases Subsingleton.elim M N
  exact h

/-- A nonzero integral endomorphism admits a left multiple equal to a positive
integer. In the finite-dimensional rational algebra the integer is a unit,
so both the endomorphism and each of its nonzero rational multiples are units. -/
theorem orderDivision (O : Type) [Ring O] [Nontrivial O]
    (h : Module.Free ℤ O ∧ Module.Finite ℤ O)
    (hinv : ∀ x : O, x ≠ 0 → ∃ (n : ℕ) (y : O), 0 < n ∧ y * x = (n : O)) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : CharZero D) (_ : FiniteDimensional ℚ D)
      (ι : O →+* D), Function.Injective ι ∧
      (∀ x : D, ∃ n : ℕ, 0 < n ∧ ∃ r : O, ι r = (n : D) * x) := by
  obtain ⟨D, ringD, algD, ι, hi, den, hfin, _⟩ := Q473.DepthBridge.rational_order O h
  let : Ring D := ringD
  let : Algebra ℚ D := algD
  let : FiniteDimensional ℚ D := hfin
  let : Nontrivial D := hi.nontrivial
  let : IsArtinianRing D := IsArtinianRing.of_finite ℚ D
  have hz : CharZero D := charZero_of_injective_algebraMap (algebraMap ℚ D).injective
  have denominator (x : D) : ∃ n : ℕ, 0 < n ∧ ∃ r : O, ι r = (n : D) * x := by
    obtain ⟨n, hn, r, hr⟩ := den x
    exact ⟨n, hn, r, hr.trans (nsmul_eq_mul n x)⟩
  have unit (n : ℕ) (hn : 0 < n) : IsUnit (n : D) := by
    have hq : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
    simpa only [map_natCast] using hq.map (algebraMap ℚ D)
  have hu (x : D) : IsUnit x ∨ x = 0 := by
    by_cases hx : x = 0
    · exact Or.inr hx
    left
    obtain ⟨n, hn, r, hr⟩ := denominator x
    have hrne : r ≠ 0 := by
      intro he
      apply hx
      apply (unit n hn).mul_left_cancel
      rw [← hr, he, map_zero, mul_zero]
    obtain ⟨m, y, hm, hy⟩ := hinv r hrne
    have hmul : IsUnit (ι y * ι r) := by
      rw [← map_mul, hy, map_natCast]
      exact unit m hm
    have hrunit := isUnit_of_mul_isUnit_right hmul
    rw [hr] at hrunit
    exact isUnit_of_mul_isUnit_right hrunit
  exact ⟨D, DivisionRing.ofIsUnitOrEqZero hu, hz, finiteRatTransport hfin, ι, hi, denominator⟩

end Q473.ModelBridge
