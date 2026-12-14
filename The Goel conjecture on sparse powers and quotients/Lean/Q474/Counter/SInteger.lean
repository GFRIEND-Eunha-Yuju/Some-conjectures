import Q474.Counter.Multiplier
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Localization.FractionRing

/-! The Section 6 counterexample in the S-integer subalgebra of Mathlib. -/

namespace Q474.Counter

open IsDedekindDomain

/-- The places of ℚ above 2, viewed on the spectrum of ℤ. -/
def aboveTwo : Set (HeightOneSpectrum ℤ) := {v | (2 : ℤ) ∈ v.asIdeal}

theorem aboveTwo_finite : aboveTwo.Finite := by
  have hn : (Ideal.span {(2 : ℤ)} : Ideal ℤ) ≠ 0 :=
    Submodule.span_singleton_eq_bot.mp.mt (by decide : (2 : ℤ) ≠ 0)
  exact (Ideal.finite_factors hn).subset fun v hv => Ideal.dvd_span_singleton.mpr hv

theorem Dyadic.mem_integer {x : ℚ} (hx : Dyadic x) :
    x ∈ aboveTwo.integer ℚ := by
  obtain ⟨j, z, hz⟩ := hx
  change ∀ v : HeightOneSpectrum ℤ, v ∉ aboveTwo → v.valuation ℚ x ≤ 1
  intro v hv
  have hv2 : v.valuation ℚ (2 : ℚ) = 1 := by
    have h : v.valuation ℚ (algebraMap ℤ ℚ (2 : ℤ)) = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := ℚ) (v := v)).mpr hv
    simpa using h
  have hint : v.valuation ℚ (z : ℚ) ≤ 1 := by
    simpa using (v.valuation_le_one (K := ℚ) z)
  rw [← hz, map_mul, map_pow, hv2, one_pow, mul_one] at hint
  exact hint

theorem unbounded_integer_hits (N : ℕ) :
    ∃ n : ℕ, N < n ∧ Even n ∧ denominator n ≠ 0 ∧
      numerator n / denominator n ∈ aboveTwo.integer ℚ := by
  obtain ⟨n, hn, he, hd, hs⟩ := unbounded_dyadic_hits N
  exact ⟨n, hn, he, hd, hs.mem_integer⟩

end Q474.Counter
