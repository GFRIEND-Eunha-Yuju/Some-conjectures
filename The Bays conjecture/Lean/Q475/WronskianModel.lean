import Mathlib

namespace Q475

/-- Orders at prime divisors of a normal projective model. Only values on
nonzero elements are used. Multiplicative constants have order zero. -/
structure DivisorSystem (K F : Type*) [Field K] [Field F] [Algebra K F] where
  places : Set (F → ℤ)
  sep : ∀ ν ∈ places, ∀ x y : F, x ≠ 0 → y ≠ 0 → ν x < ν y →
    x + y ≠ 0 ∧ ν (x + y) = ν x
  sc : ∀ ν ∈ places, ∀ (a : K) (x : F), a ≠ 0 → x ≠ 0 → ν (a • x) = ν x
  div : ∀ ν ∈ places, ∀ x y : F, x ≠ 0 → y ≠ 0 → ν (x/y) = ν x - ν y
  support : ∀ x : F, x ≠ 0 → {ν ∈ places | ν x ≠ 0}.Finite
  constants : ∀ x : F, x ≠ 0 → (∀ ν ∈ places, ν x = 0) →
    ∃ c : K, algebraMap K F c = x

/-- The divisor theorem for function fields over the algebraic numbers. -/
def FunctionFieldDivisors : Prop :=
  ∀ F : IntermediateField (algebraicClosure ℚ ℂ) ℂ, F.FG →
    Nonempty (DivisorSystem (algebraicClosure ℚ ℂ) F)

/-- Existence of one derivation whose field of constants is the base field. -/
def FunctionFieldDerivations : Prop :=
  ∀ F : IntermediateField (algebraicClosure ℚ ℂ) ℂ, F.FG →
    ∃ D : Derivation (algebraicClosure ℚ ℂ) F F, ∀ x : F, D x = 0 →
      ∃ c : algebraicClosure ℚ ℂ, algebraMap (algebraicClosure ℚ ℂ) F c = x

end Q475
