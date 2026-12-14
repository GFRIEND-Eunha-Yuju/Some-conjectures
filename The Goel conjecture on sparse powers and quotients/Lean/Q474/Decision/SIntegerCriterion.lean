import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! Encoding a finite set of places by one algebraic integer, and a bound for
clearing the part of a denominator supported on those places. -/
namespace Q474.Decision

open IsDedekindDomain NumberField
open scoped nonZeroDivisors

def placeSupport {R : Type*} [CommRing R] [IsDedekindDomain R] (z : R) :
    Set (HeightOneSpectrum R) := {v | z ∈ v.asIdeal}

variable {K : Type*} [Field K] [NumberField K]

theorem placeSupport_finite {z : 𝓞 K} (hz : z ≠ 0) : (placeSupport z).Finite := by
  have hn : (Ideal.span {z} : Ideal (𝓞 K)) ≠ 0 := Submodule.span_singleton_eq_bot.mp.mt hz
  exact (Ideal.finite_factors hn).subset fun _ hv => Ideal.dvd_span_singleton.mpr hv

private theorem not_mem_high_pow (v : HeightOneSpectrum (𝓞 K)) {D : ℕ} (hD : 0 < D) :
    (D : 𝓞 K) ∉ v.asIdeal ^ (D ^ Module.finrank ℚ K) := by
  intro h
  have h₀ : v.asIdeal.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  have h₁ : v.asIdeal.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
  have h₂ : 2 ≤ v.asIdeal.absNorm := by omega
  have hd := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr h)
  rw [map_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
  exact Nat.lt_two_pow_self.not_ge
    (le_trans (Nat.pow_le_pow_left h₂ _) (Nat.le_of_dvd (pow_pos hD _) hd))

private theorem integral_iff_finite_places (x : K) :
    IsIntegral ℤ x ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x ≤ 1 := by
  constructor
  · intro h v
    exact v.valuation_le_one (K := K) (⟨x, h⟩ : 𝓞 K)
  · intro h
    obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x h
    exact y.isIntegral_coe

theorem mem_integer_iff_mul_pow (z : 𝓞 K) {x : K} {D : ℕ} (hD : 0 < D)
    (hx : IsIntegral ℤ ((D : K) * x)) :
    x ∈ (placeSupport z).integer K ↔
      IsIntegral ℤ ((z : K) ^ (D ^ Module.finrank ℚ K) * x) := by
  rw [integral_iff_finite_places]
  change (∀ v : HeightOneSpectrum (𝓞 K), z ∉ v.asIdeal → v.valuation K x ≤ 1) ↔ _
  constructor
  · intro h v
    rw [map_mul]
    by_cases hz : z ∈ v.asIdeal
    · have hsmall := (v.intValuation_le_pow_iff_mem _ _).mpr
        (Ideal.pow_mem_pow hz (D ^ Module.finrank ℚ K))
      have hbig := lt_of_not_ge (mt (v.intValuation_le_pow_iff_mem _ _).mp
        (not_mem_high_pow v hD))
      have hcomp : v.valuation K ((z : K) ^ (D ^ Module.finrank ℚ K)) ≤
          v.valuation K (D : K) := by
        have hmap : v.valuation K (algebraMap (𝓞 K) K (z ^ (D ^ Module.finrank ℚ K))) ≤
            v.valuation K (algebraMap (𝓞 K) K (D : 𝓞 K)) := by
          rw [v.valuation_of_algebraMap, v.valuation_of_algebraMap]
          exact hsmall.trans hbig.le
        rw [map_pow (algebraMap (𝓞 K) K), map_natCast] at hmap
        exact hmap
      have hd := (integral_iff_finite_places _).mp hx v
      rw [map_mul] at hd
      exact le_trans (mul_le_mul_of_nonneg_right hcomp zero_le) hd
    · have hu : v.valuation K (z : K) = 1 :=
        (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) (v := v)).mpr hz
      rw [map_pow, hu, one_pow, one_mul]
      exact h v hz
  · intro h v hz
    have hu : v.valuation K (z : K) = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) (v := v)).mpr hz
    have hv := h v
    rwa [map_mul, map_pow, hu, one_pow, one_mul] at hv

/-- One fixed power detects integrality when its denominator is bounded. -/
theorem isIntegral_of_mul_pow (B : ℕ) (hB : 0 < B) (x : K)
    (h : IsIntegral ℤ ((B : K) * x ^ (B ^ Module.finrank ℚ K))) :
    IsIntegral ℤ x := by
  apply (integral_iff_finite_places x).mpr
  intro v
  by_contra! hx
  have hx₀ : v.valuation K x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
  have hp : WithZero.exp (1 : ℤ) ≤ v.valuation K x := by
    have ht : 0 < WithZero.log (v.valuation K x) := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_zero, WithZero.exp_log hx₀]
      exact hx
    rw [← WithZero.exp_log hx₀, WithZero.exp_le_exp]
    exact ht
  let n := B ^ Module.finrank ℚ K
  have hpow : WithZero.exp (n : ℤ) ≤ v.valuation K x ^ n := by
    have hh := pow_le_pow_left₀ zero_le hp n
    rwa [← WithZero.exp_nsmul, nsmul_one] at hh
  have hb : WithZero.exp (-(n : ℤ)) < v.valuation K (B : K) := by
    have hb' : WithZero.exp (-(n : ℤ)) <
        v.valuation K (algebraMap (𝓞 K) K (B : 𝓞 K)) := by
      rw [v.valuation_of_algebraMap]
      exact lt_of_not_ge (mt (v.intValuation_le_pow_iff_mem _ _).mp (not_mem_high_pow v hB))
    rwa [map_natCast] at hb'
  have hh := (integral_iff_finite_places _).mp h v
  rw [map_mul, map_pow] at hh
  apply (not_lt_of_ge hh)
  calc
    1 = WithZero.exp (-(n : ℤ)) * WithZero.exp (n : ℤ) := by
      rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    _ < v.valuation K (B : K) * WithZero.exp (n : ℤ) :=
      mul_lt_mul_of_pos_right hb (by simp)
    _ ≤ v.valuation K (B : K) * v.valuation K x ^ n :=
      mul_le_mul_of_nonneg_left hpow zero_le

private theorem exists_singleton_support (v : HeightOneSpectrum (𝓞 K)) :
    ∃ z : 𝓞 K, z ≠ 0 ∧ placeSupport z = {v} := by
  let I : (Ideal (𝓞 K))⁰ := ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.prime.ne_zero⟩
  let m := orderOf (ClassGroup.mk0 I)
  have hm : 0 < m := orderOf_pos _
  have he : ClassGroup.mk0 (I ^ m) = 1 := by
    rw [map_pow]
    exact pow_orderOf_eq_one _
  have hp : (v.asIdeal ^ m).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff (SetLike.coe_mem (I ^ m))).mp he
  letI := hp
  let z := Submodule.IsPrincipal.generator (v.asIdeal ^ m)
  have heq : v.asIdeal ^ m = Ideal.span {z} := (Ideal.span_singleton_generator _).symm
  refine ⟨z, ?_, ?_⟩
  · intro h
    exact pow_ne_zero m v.prime.ne_zero
      (heq.trans (Submodule.span_singleton_eq_bot.mpr h))
  · ext w
    change z ∈ w.asIdeal ↔ w = v
    rw [← Ideal.dvd_span_singleton, ← heq]
    constructor
    · intro h
      have hle := Ideal.dvd_iff_le.mp (w.prime.dvd_of_dvd_pow h)
      exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle).symm
    · rintro rfl
      exact dvd_pow_self _ (Nat.ne_of_gt hm)

/-- Any finite set of primes of the maximal order can be supplied by a
single nonzero integer of the field. -/
theorem exists_placeSupport (S : Set (HeightOneSpectrum (𝓞 K))) (h : S.Finite) :
    ∃ z : 𝓞 K, z ≠ 0 ∧ placeSupport z = S := by
  induction S, h using Set.Finite.induction_on with
  | empty =>
    refine ⟨1, one_ne_zero, ?_⟩
    ext v
    exact iff_of_false (fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
      (Set.notMem_empty _)
  | @insert v S _ _ ih =>
    obtain ⟨w, hw, he⟩ := exists_singleton_support v
    obtain ⟨z, hz, hs⟩ := ih
    refine ⟨w * z, mul_ne_zero hw hz, ?_⟩
    have hu : placeSupport (w * z) = placeSupport w ∪ placeSupport z := by
      ext u
      exact u.isPrime.mul_mem_iff_mem_or_mem
    rw [hu, he, hs, Set.singleton_union]

end Q474.Decision
