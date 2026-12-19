import Q478.Twelve

/-!
# Example 5.2 over the dyadic integers

The base ring is the localization of the integers inside the rationals. An integral
Legendre parameter is the image of the coordinate under a point of the affine chart.
The product of the integral chart with the quotient of the base-ring units by squares
is in bijection with the twelve entries of the list `representatives`.
-/

namespace Q478.Twelve

open Polynomial

noncomputable section

/-- The subalgebra `ℤ[1/2]` of `ℚ`, obtained by inverting the powers of two. -/
abbrev dyadicRing : Subalgebra ℤ ℚ :=
  Localization.subalgebra ℚ (Submonoid.powers (2 : ℤ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num))

/-- The type of dyadic rationals, with its induced commutative ring structure. -/
abbrev DyadicInt := ↥dyadicRing

/-- Image of the actual unit group of `ℤ[1/2]` in `ℚ`. -/
def IntegralUnit (x : ℚ) : Prop :=
  ∃ u : DyadicIntˣ, ((u : DyadicInt) : ℚ) = x

/-- Denominator inverted in the Legendre chart of Example 5.2. -/
def legendreDen : Polynomial DyadicInt := X * (X - 1)

/-- Coordinate ring `ℤ[1/2][X, 1/(X(X-1))]`. -/
abbrev LegendreRing := Localization.Away legendreDen

/-- The coordinate on the principal open. -/
def legendreCoord : LegendreRing := algebraMap (Polynomial DyadicInt) LegendreRing X

/-- A rational parameter extends to an integral point of the Legendre chart. -/
def IntegralParameter (t : ℚ) : Prop :=
  ∃ f : LegendreRing →ₐ[DyadicInt] DyadicInt, (f legendreCoord : ℚ) = t

/-- Every ideal comes from a principal ideal of `ℤ` by extension of scalars. -/
theorem dyadicSubalgebra_pid : IsPrincipalIdealRing DyadicInt := by
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers (2 : ℤ)) DyadicInt I]
  exact Submodule.IsPrincipal.map_ringHom _ (by infer_instance)

/-- In particular the residue characteristic two is excluded from this base. -/
theorem dyadic_two_isUnit : IsUnit (2 : DyadicInt) := by
  simpa only [eq_intCast, Int.cast_ofNat] using
    IsLocalization.Away.algebraMap_isUnit (S := DyadicInt) (2 : ℤ)

/-- Clearing the power of two in a unit leaves a divisor of a power of two in `ℤ`. -/
theorem dyadicUnit_of_isUnit (z : DyadicInt) (hz : IsUnit z) : DyadicUnit (z : ℚ) := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (2 : ℤ) z
  have hu : IsUnit (algebraMap ℤ DyadicInt a) := by
    rw [← ha]
    exact hz.mul (IsLocalization.Away.algebraMap_pow_isUnit (2 : ℤ) n)
  obtain ⟨m, hm⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (2 : ℤ)).mp hu
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow Int.prime_two m).mp hm
  have hsign := Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_iff_associated.mpr hi)
  have hq : (z : ℚ) * 2 ^ n = (a : ℚ) := by
    have h := congrArg dyadicRing.val ha
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes] at h
    simpa only [eq_intCast, Int.cast_ofNat, Subalgebra.val_apply] using h
  refine ⟨(i : ℤ) - n, ?_⟩
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast, ← neg_div,
    eq_div_iff (by positivity), eq_div_iff (by positivity), hq]
  exact_mod_cast hsign

/-- Integer powers, including negative ones, are taken in the actual unit group. -/
theorem integralUnit_two_zpow (n : ℤ) : IntegralUnit ((2 : ℚ) ^ n) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := DyadicInt) (2 : ℤ)
  let f : DyadicInt →* ℚ := dyadicRing.val.toMonoidHom
  have hu : f (h.unit : DyadicInt) = 2 := by
    rw [h.unit_spec]
    change dyadicRing.val (algebraMap ℤ DyadicInt 2) = _
    rw [AlgHom.commutes, eq_intCast, Int.cast_ofNat]
  refine ⟨h.unit ^ n, ?_⟩
  change ((Units.map f (h.unit ^ n) : ℚˣ) : ℚ) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map, hu]

/-- The unit predicate of the existing enumeration is exactly the image of the unit group. -/
theorem integralUnit_iff (x : ℚ) : IntegralUnit x ↔ DyadicUnit x := by
  constructor
  · rintro ⟨u, rfl⟩
    exact dyadicUnit_of_isUnit u u.isUnit
  · rintro ⟨n, rfl | rfl⟩
    · exact integralUnit_two_zpow n
    · obtain ⟨u, hu⟩ := integralUnit_two_zpow n
      exact ⟨-u, by simp [hu]⟩

/-- Version of the unit criterion for elements already in the base ring. -/
theorem isUnit_iff_dyadicUnit (z : DyadicInt) : IsUnit z ↔ DyadicUnit (z : ℚ) := by
  refine ⟨dyadicUnit_of_isUnit z, fun hz ↦ ?_⟩
  obtain ⟨u, hu⟩ := (integralUnit_iff _).mpr hz
  exact ⟨u, Subtype.ext hu⟩

/-- The universal property of the localized polynomial ring, in the given coordinate. -/
theorem legendre_point_iff (z : DyadicInt) :
    (∃ f : LegendreRing →ₐ[DyadicInt] DyadicInt, f legendreCoord = z) ↔
      IsUnit (z * (z - 1)) := by
  constructor
  · rintro ⟨f, rfl⟩
    have h := IsLocalization.Away.algebraMap_isUnit (S := LegendreRing) legendreDen
    simpa only [legendreDen, legendreCoord, map_mul, map_sub, map_one] using h.map f
  · intro h
    have hu : IsUnit (aeval z legendreDen) := by
      simpa only [legendreDen, map_mul, map_sub, map_one, aeval_X] using h
    refine ⟨IsLocalization.Away.liftAlgHom legendreDen (f := aeval z) hu, ?_⟩
    rw [legendreCoord, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact aeval_X z

/-- A point of the localized polynomial algebra is determined by the value of `X`. -/
theorem legendre_point_ext {f g : LegendreRing →ₐ[DyadicInt] DyadicInt}
    (h : f legendreCoord = g legendreCoord) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers legendreDen)
  exact Polynomial.algHom_ext h

/-- Integrality means that both factors in the denominator are units of `ℤ[1/2]`. -/
theorem integralParameter_units_iff (t : ℚ) :
    IntegralParameter t ↔ IntegralUnit t ∧ IntegralUnit (1 - t) := by
  constructor
  · rintro ⟨f, rfl⟩
    have h := (legendre_point_iff _).mp ⟨f, rfl⟩
    obtain ⟨ht, hs⟩ := IsUnit.mul_iff.mp h
    have hu := IsUnit.sub_iff.mp hs
    exact ⟨⟨ht.unit, by rw [ht.unit_spec]⟩, ⟨hu.unit, by rw [hu.unit_spec]; simp⟩⟩
  · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
    have he : (v : DyadicInt) = 1 - (u : DyadicInt) := Subtype.ext (by simpa using hv)
    have h : IsUnit ((u : DyadicInt) - 1) := IsUnit.sub_iff.mpr ⟨v, he⟩
    obtain ⟨f, hf⟩ := (legendre_point_iff _).mpr (u.isUnit.mul h)
    exact ⟨f, by rw [hf]⟩

/-- The bridge from actual integral points to the two power conditions in `Twelve`. -/
theorem integralParameter_iff (t : ℚ) :
    IntegralParameter t ↔ DyadicUnit t ∧ DyadicUnit (1 - t) := by
  rw [integralParameter_units_iff, integralUnit_iff, integralUnit_iff]

/-- Units map to nonzero rationals. -/
theorem IntegralUnit.ne_zero {x : ℚ} (hx : IntegralUnit x) : x ≠ 0 := by
  obtain ⟨u, rfl⟩ := hx
  exact (u.isUnit.map dyadicRing.val).ne_zero

/-- A rational square root of a dyadic unit is itself a dyadic unit. -/
theorem integralUnit_of_sq {q : ℚ} (hq : IntegralUnit (q ^ 2)) : IntegralUnit q := by
  let : IsPrincipalIdealRing DyadicInt := dyadicSubalgebra_pid
  obtain ⟨u, hu⟩ := hq
  have hm : q ^ 2 ∈ dyadicRing := hu ▸ (u : DyadicInt).property
  obtain ⟨v, hv⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_pow_mem_subalgebra
    (by decide : 0 < (2 : ℕ)) hm
  change (v : ℚ) = q at hv
  have hs : IsUnit (v ^ 2) := by
    refine ⟨u, Subtype.ext ?_⟩
    rw [Subalgebra.coe_pow, hv, hu]
  have h := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hs
  exact ⟨h.unit, by rw [h.unit_spec, hv]⟩

/-- Square equivalence between two units over `ℚ` already holds over `ℤ[1/2]`. -/
theorem integralUnit_of_mul_sq {x a q : ℚ} (hx : IntegralUnit x) (ha : IntegralUnit a)
    (h : x = a * q ^ 2) : IntegralUnit q := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := ha
  apply integralUnit_of_sq
  refine ⟨v⁻¹ * u, ?_⟩
  rw [Units.val_mul, Subalgebra.coe_mul, h, ← mul_assoc, ← Subalgebra.coe_mul, Units.inv_mul,
    Subalgebra.coe_one, one_mul]

/-- All rational images of points over the base ring. -/
theorem integral_parameters (t : ℚ) :
    IntegralParameter t ↔ t = -1 ∨ t = 1 / 2 ∨ t = 2 :=
  (integralParameter_iff t).trans (parameters t)

/-- Each of the three parameters gives a unique map on coordinate rings. -/
theorem legendre_unique_point_iff (t : ℚ) :
    (∃! f : LegendreRing →ₐ[DyadicInt] DyadicInt, (f legendreCoord : ℚ) = t) ↔
      t = -1 ∨ t = 1 / 2 ∨ t = 2 := by
  rw [← integral_parameters]
  refine ⟨ExistsUnique.exists, ?_⟩
  rintro ⟨f, hf⟩
  exact ⟨f, hf, fun _ hg ↦ legendre_point_ext (Subtype.ext (hg.trans hf.symm))⟩

theorem integral_parameter_j (t : ℚ) (ht : IntegralParameter t) : legendreJ t = 1728 :=
  parameter_j t ((integralParameter_iff t).mp ht)

/-- Every listed pair is realized over `ℤ[1/2]` and has the claimed invariant. -/
theorem integral_listed_valid (t a : ℚ) (h : (t, a) ∈ representatives) :
    IntegralParameter t ∧ IntegralUnit a ∧ legendreJ t = 1728 := by
  obtain ⟨ht, hs, ha, hj⟩ := listed_valid t a h
  exact ⟨(integralParameter_iff t).mpr ⟨ht, hs⟩, (integralUnit_iff a).mpr ha, hj⟩

/-- A unit coefficient has exactly one listed representative up to rational squares. -/
theorem dyadicIntegral_exactly_once (t x : ℚ) (ht : IntegralParameter t) (hx : IntegralUnit x) :
    ∃! p : ℚ × ℚ, p ∈ representatives ∧ p.1 = t ∧ ∃ q : ℚ, q ≠ 0 ∧ x = p.2 * q ^ 2 := by
  obtain ⟨h₁, h₂⟩ := (integralParameter_iff t).mp ht
  exact exactly_once t x h₁ h₂ ((integralUnit_iff x).mp hx)

/-- The same unique representative works modulo squares of actual base-ring units. -/
theorem integral_unit_exactly_once (t x : ℚ) (ht : IntegralParameter t) (hx : IntegralUnit x) :
    ∃! p : ℚ × ℚ, p ∈ representatives ∧ p.1 = t ∧
      ∃ u : DyadicIntˣ, x = p.2 * ((u : DyadicInt) : ℚ) ^ 2 := by
  refine (existsUnique_congr ?_).mp (dyadicIntegral_exactly_once t x ht hx)
  intro p
  refine and_congr_right fun hp ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨q, _, hq⟩
    have ha := (integral_listed_valid p.1 p.2 hp).2.1
    obtain ⟨u, hu⟩ := integralUnit_of_mul_sq hx ha hq
    exact ⟨u, by rw [hu, hq]⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, (u.isUnit.map dyadicRing.val).ne_zero, hu⟩

/-- A rational coefficient whose square class has a base-ring unit representative. -/
def IntegralSquareClass (x : ℚ) : Prop :=
  ∃ a : ℚ, IntegralUnit a ∧ ∃ q : ℚ, q ≠ 0 ∧ x = a * q ^ 2

/-- The list detects precisely the rational square classes with integral representatives. -/
theorem integral_squareClass_iff (t x : ℚ) :
    IntegralParameter t ∧ IntegralSquareClass x ↔
      ∃! p : ℚ × ℚ, p ∈ representatives ∧ p.1 = t ∧ ∃ q : ℚ, q ≠ 0 ∧ x = p.2 * q ^ 2 := by
  constructor
  · rintro ⟨ht, a, ha, q, hq, rfl⟩
    obtain ⟨p, ⟨hp, hp₁, b, hb, hab⟩, huniq⟩ := dyadicIntegral_exactly_once t a ht ha
    refine ⟨p, ⟨hp, hp₁, b * q, mul_ne_zero hb hq, by rw [hab, mul_pow, mul_assoc]⟩, ?_⟩
    rintro r ⟨hr, hr₁, w, hw, he⟩
    refine huniq r ⟨hr, hr₁, w / q, div_ne_zero hw hq, ?_⟩
    rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hq)]
    exact he
  · rintro ⟨p, ⟨hp, hpt, hx⟩, _⟩
    obtain ⟨ht, ha, _⟩ := integral_listed_valid p.1 p.2 hp
    exact ⟨hpt ▸ ht, p.2, ha, hx⟩

/-- The actual group of unit square classes of `ℤ[1/2]`. -/
abbrev UnitSquareClasses := DyadicIntˣ ⧸ (powMonoidHom (α := DyadicIntˣ) 2).range

/-- Express equality in the quotient in the rational coordinates used by the list. -/
theorem unitSquareClasses_eq_iff (u v : DyadicIntˣ) :
    (u : UnitSquareClasses) = (v : UnitSquareClasses) ↔
      ∃ w : DyadicIntˣ, ((u : DyadicInt) : ℚ) =
        ((v : DyadicInt) : ℚ) * ((w : DyadicInt) : ℚ) ^ 2 := by
  rw [QuotientGroup.eq_iff_div_mem, MonoidHom.mem_range]
  apply exists_congr
  intro w
  change w ^ 2 = u / v ↔ _
  rw [eq_comm, div_eq_iff_eq_mul, mul_comm (w ^ 2), ← Units.val_inj,
    Units.val_mul, Units.val_pow_eq_pow_val, ← Subtype.val_inj, Subalgebra.coe_mul,
    Subalgebra.coe_pow]

/-- The integral chart paired with a class of unit coefficients. -/
abbrev IntegralClasses := (LegendreRing →ₐ[DyadicInt] DyadicInt) × UnitSquareClasses

/-- Realize an entry of the rational list as an integral point and a unit square class. -/
def listedClass (p : {p // p ∈ representatives}) : IntegralClasses :=
  let h := integral_listed_valid p.val.1 p.val.2 p.property
  (h.1.choose, (h.2.1.choose : UnitSquareClasses))

theorem listedClass_eq_iff (p : {p // p ∈ representatives})
    (f : LegendreRing →ₐ[DyadicInt] DyadicInt) (u : DyadicIntˣ) :
    listedClass p = (f, (u : UnitSquareClasses)) ↔
      p.val.1 = (f legendreCoord : ℚ) ∧
        ∃ w : DyadicIntˣ, ((u : DyadicInt) : ℚ) = p.val.2 * ((w : DyadicInt) : ℚ) ^ 2 := by
  have h := integral_listed_valid p.val.1 p.val.2 p.property
  change (h.1.choose, (h.2.1.choose : UnitSquareClasses)) = (f, (u : UnitSquareClasses)) ↔ _
  rw [Prod.mk.injEq]
  refine and_congr ?_ ?_
  · constructor
    · intro he
      rw [← he]
      exact h.1.choose_spec.symm
    · exact fun he ↦ legendre_point_ext (Subtype.ext (h.1.choose_spec.trans he))
  · rw [eq_comm, unitSquareClasses_eq_iff, h.2.1.choose_spec]

/-- The realization of the list is injective and exhaustive on the product. -/
theorem listedClass_bijective : Function.Bijective listedClass := by
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨f, a⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨p, ⟨hp, he⟩, huniq⟩ :=
    integral_unit_exactly_once (f legendreCoord) u ⟨f, rfl⟩ ⟨u, rfl⟩
  refine ⟨⟨p, hp⟩, (listedClass_eq_iff _ f u).mpr he, ?_⟩
  exact fun q hq ↦ Subtype.ext (huniq q.val ⟨q.property, (listedClass_eq_iff q f u).mp hq⟩)

/-- The twelve representatives classify integral parameters with unit square classes. -/
def integralClassesEquiv : {p // p ∈ representatives} ≃ IntegralClasses :=
  Equiv.ofBijective listedClass listedClass_bijective

theorem integralClasses_card : Nat.card IntegralClasses = 12 := by
  rw [← Nat.card_congr integralClassesEquiv,
    ← Nat.card_congr (List.Nodup.getEquiv representatives list_check.2), Nat.card_fin, list_check.1]

end

end Q478.Twelve
