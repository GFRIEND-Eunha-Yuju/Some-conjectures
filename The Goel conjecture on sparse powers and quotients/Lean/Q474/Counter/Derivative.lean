import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Tactic.Ring

/-! Euler differentiation of Laurent polynomials along an integral weight. -/

namespace Q474.Counter

variable {K A : Type*} [CommRing K] [AddCommGroup A] (w : A →+ ℤ)

/-- The Euler operator multiplies each coefficient by the weight of its exponent. -/
noncomputable def euler (f : AddMonoidAlgebra K A) : AddMonoidAlgebra K A :=
  .ofCoeff (Finsupp.onFinset f.coeff.support (fun a => (w a : K) * f.coeff a) (by
    intro a ha
    exact Finsupp.mem_support_iff.mpr (fun h => ha (by simp [h]))))

theorem euler_apply (f : AddMonoidAlgebra K A) (a : A) :
    (euler w f).coeff a = (w a : K) * f.coeff a := rfl

@[simp] theorem euler_zero : euler w (0 : AddMonoidAlgebra K A) = 0 := by
  ext a
  simp [euler_apply]

theorem euler_add (f g : AddMonoidAlgebra K A) :
    euler w (f + g) = euler w f + euler w g := by
  ext a
  simp [euler_apply, mul_add]

theorem euler_sub (f g : AddMonoidAlgebra K A) :
    euler w (f - g) = euler w f - euler w g := by
  ext a
  simp [euler_apply, mul_sub]

theorem euler_single (a : A) (k : K) :
    euler w (AddMonoidAlgebra.single a k) = AddMonoidAlgebra.single a ((w a : K) * k) := by
  classical
  ext b
  by_cases h : a = b
  · subst b
    simp [euler_apply]
  · simp [euler_apply, h]

/-- The coefficient at `b` of a product with a monomial of exponent `a` uses the
coefficient at `-a + b` of the other factor. Additivity of the weight gives Leibniz's rule. -/
theorem euler_mul (f g : AddMonoidAlgebra K A) :
    euler w (f * g) = euler w f * g + f * euler w g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [add_mul, euler_add, hx, hy, euler_add, add_mul, add_mul]
    exact add_add_add_comm _ _ _ _
  | single a k =>
    ext b
    simp only [euler_single, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      euler_apply, AddMonoidAlgebra.coeff_single_mul_apply, map_add, map_neg,
      Int.cast_add, Int.cast_neg]
    ring

end Q474.Counter
