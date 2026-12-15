import PadicAutomorphism
import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import Mathlib.RingTheory.Valuation.Integral

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith.Local Polynomial

namespace Q478.External
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1400000
variable {p : Nat.Primes}

theorem positive_root_integral (P : Polynomial (integers (Qpbar p)))
    (hu : IsUnit P.leadingCoeff) (x : Qpbar p) (hx : aeval x P = 0) :
    x ∈ integers (Qpbar p) := by
  obtain ⟨u, hu⟩ := hu
  apply valuation_integers.mem_of_integral
  refine ⟨C (↑(u⁻¹) : integers (Qpbar p)) * P, ?_, ?_⟩
  · unfold Monic
    rw [leadingCoeff_mul, leadingCoeff_C, ← hu, Units.inv_mul]
  · rw [← aeval_def, map_mul, hx, mul_zero]

#print axioms positive_root_integral
end Q478.External
