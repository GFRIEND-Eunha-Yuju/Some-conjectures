import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Field.Defs

namespace Q474.Counter

/-- A surviving coefficient of a convolution has a contributing pair of exponents. -/
theorem support_decompose {K A : Type*} [Field K] [AddCommGroup A]
    (p q : AddMonoidAlgebra K A) {x : A} (hx : x ∈ (p * q).coeff.support) :
    ∃ a ∈ p.coeff.support, ∃ b ∈ q.coeff.support, x = a + b := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hx)
  exact ⟨a, ha, b, hb, hab.symm⟩

end Q474.Counter
