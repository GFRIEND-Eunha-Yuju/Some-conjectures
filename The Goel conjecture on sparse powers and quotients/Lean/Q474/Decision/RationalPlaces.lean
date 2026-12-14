import Q474.Decision.RationalIntegral
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Localization.FractionRing

/-! Compare the denominator test with the S-integer subalgebra of ℚ. -/
namespace Q474.Decision.Rational

open IsDedekindDomain

def places (S : List ℕ) : Set (HeightOneSpectrum ℤ) :=
  {v | ∃ p ∈ S, Nat.Prime p ∧ (p : ℤ) ∈ v.asIdeal}

theorem places_finite (S : List ℕ) : (places S).Finite := by
  induction S with
  | nil => simp [places]
  | cons p S ih =>
    have hf : {v : HeightOneSpectrum ℤ | Nat.Prime p ∧ (p : ℤ) ∈ v.asIdeal}.Finite := by
      by_cases hp : Nat.Prime p
      · have hn : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ 0 :=
          Submodule.span_singleton_eq_bot.mp.mt (Int.natCast_ne_zero.mpr hp.ne_zero)
        exact (Ideal.finite_factors hn).subset fun _ hv => Ideal.dvd_span_singleton.mpr hv.2
      · simp [hp]
    refine (hf.union ih).subset ?_
    rintro v ⟨q, hq, hprime, hmem⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inl ⟨hprime, hmem⟩
    · exact Or.inr ⟨q, hq, hprime, hmem⟩

theorem mem_integer_iff (S : List ℕ) (x : ℚ) :
    x ∈ (places S).integer ℚ ↔ ∀ p : ℕ, Nat.Prime p → p ∣ x.den → p ∈ S := by
  change (∀ v : HeightOneSpectrum ℤ, v ∉ places S → v.valuation ℚ x ≤ 1) ↔ _
  constructor
  · intro h p hp hd
    have hn : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    let v : HeightOneSpectrum ℤ :=
      ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime hn).mpr (Nat.prime_iff_prime_int.mp hp),
        mt Ideal.span_singleton_eq_bot.mp hn⟩
    have hv : v ∈ places S := by
      by_contra hv
      exact (Rat.valuation_le_one_iff_den.mp (h v hv))
        (Ideal.mem_span_singleton.mpr (Int.ofNat_dvd.mpr hd))
    obtain ⟨q, hq, hqp, hmem⟩ := hv
    have hdq : p ∣ q := Int.ofNat_dvd.mp (Ideal.mem_span_singleton.mp hmem)
    exact (Nat.prime_dvd_prime_iff_eq hp hqp).mp hdq ▸ hq
  · intro h v hv
    apply Rat.valuation_le_one_iff_den.mpr
    intro hden
    letI : v.asIdeal.IsPrime := v.isPrime
    obtain ⟨p, hp⟩ := CharP.exists (ℤ ⧸ v.asIdeal)
    have hcon (m : ℕ) : (m : ℤ) ∈ v.asIdeal ↔ p ∣ m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero_iff (ℤ ⧸ v.asIdeal) p]
    have hd := (hcon x.den).mp hden
    have hprime : Nat.Prime p := by
      apply CharP.char_prime_of_ne_zero (ℤ ⧸ v.asIdeal)
      intro he
      exact x.den_ne_zero (by simpa [he] using hd)
    exact hv ⟨p, h p hprime hd, hprime, (hcon p).mpr dvd_rfl⟩

theorem integralTest_iff_integer (S : List ℕ) (a : Code) :
    integralTest S a = true ↔ decode a ∈ (places S).integer ℚ :=
  (integralTest_iff S a).trans (mem_integer_iff S (decode a)).symm

end Q474.Decision.Rational
