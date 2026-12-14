import Q476.GrowthMinimalPolynomial
import Q476.GrowthPowerTable
import Q476.GrowthStructureField

/-! Construct the input number field from a monic irreducible polynomial.
    The coefficient convention is X^(n+1) minus the given polynomial. -/

namespace Q476.Growth

open Polynomial

variable {n : ℕ} (p : Fin (n+1) → ℚ)
  (hirr : Irreducible (X ^ (n+1) - ∑ i, C (p i) * X ^ i.val))

include hirr in
theorem valid_power_table : (tableOfPowers p).Valid := by
  obtain ⟨K, F, N, θ, b, hpow, hrel⟩ := exists_number_field_power_basis p hirr
  letI : Field K := F
  letI : NumberField K := N
  exact tableOfPowers_valid p θ b hpow hrel

/-- A coordinate vector of rationals, with field operations obtained from p. -/
abbrev PowerField := StructureTable.Value (valid_power_table p hirr)

def powerFieldData : FieldData (PowerField p hirr) :=
  StructureTable.arithmetic (valid_power_table p hirr)

end Q476.Growth
