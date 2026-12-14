import Mathlib
import Q476.GrowthEncode
import Q476.GrowthIntegralCharpoly
import Q476.GrowthCharpolyIntegral
import Q476.GrowthCheckCharpoly

/-! Arithmetic of a number field given by a list of rational basis elements. -/

namespace Q476.Growth

structure RationalTable (K : Type*) [Field K] [NumberField K] where
  rank : ℕ
  table : Fin rank → K
  valid : ∃ b : Module.Basis (Fin rank) ℚ K, ∀ i, table i = b i

namespace RationalTable

variable {K : Type*} [Field K] [NumberField K] (t : RationalTable K)

theorem rank_eq : t.rank = Module.finrank ℚ K := by
  obtain ⟨b, _⟩ := t.valid
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

variable [DecidableEq K]

def multiplication (x : K) : Matrix (Fin t.rank) (Fin t.rank) ℚ :=
  Matrix.of fun i j => rationalCoordinates t.table t.valid (x * t.table j) i

theorem multiplication_eq (x : K) (b : Module.Basis (Fin t.rank) ℚ K)
    (hb : ∀ i, t.table i = b i) :
    t.multiplication x = Algebra.leftMulMatrix b x := by
  ext i j
  rw [multiplication, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul,
    rationalCoordinates_eq_repr t.table t.valid b hb, hb]

def trace (x : K) : ℚ := (t.multiplication x).trace

theorem trace_eq (x : K) : t.trace x = Algebra.trace ℚ K x := by
  obtain ⟨b, hb⟩ := t.valid
  rw [trace, t.multiplication_eq x b hb, Algebra.trace_eq_matrix_trace b]

def integral (x : K) : Bool := integralCharacteristic (t.multiplication x)

theorem integral_iff (x : K) : t.integral x = true ↔ IsIntegral ℤ x := by
  obtain ⟨b, hb⟩ := t.valid
  rw [integral, t.multiplication_eq x b hb, integralCharacteristic_iff]
  exact ⟨isIntegral_of_leftMulMatrix_coeff b x, integral_charpoly b⟩

end RationalTable
end Q476.Growth
