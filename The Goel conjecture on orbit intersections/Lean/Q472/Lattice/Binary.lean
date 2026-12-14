import Q472.Lattice.Basic
import Q472.Lattice.Bezout

/-!
The first nontrivial equation cuts the integer plane down to an affine
line or the empty set. The inverse parameter is integral because the
reduced coefficients and their Bézout coefficients give determinant -1.
-/
namespace Q472.Lattice.Binary

open Q472.Lattice.Bezout

private theorem primitive (a b u v z x y : ℤ) (hu : a * u + b * v = 1) :
    (∃ t : ℤ, u * z + b * t = x ∧ v * z + (-a) * t = y) ↔ a * x + b * y = z := by
  constructor
  · rintro ⟨t, hx, hy⟩
    rw [← hx, ← hy]
    calc
      _ = (a * u + b * v) * z := by ring
      _ = z := by rw [hu, one_mul]
  · intro hz
    refine ⟨v * x - u * y, ?_, ?_⟩
    · rw [← hz]
      calc
        _ = (a * u + b * v) * x := by ring
        _ = x := by rw [hu, one_mul]
    · rw [← hz]
      calc
        _ = (a * u + b * v) * y := by ring
        _ = y := by rw [hu, one_mul]

def solve (a b c : ℤ) : Option Line :=
  if g a b ∣ c then
    some ⟨u a b * (c / g a b), B a b, v a b * (c / g a b), -A a b⟩
  else none

theorem solve_iff (a b c x y : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    Represents (solve a b c) x y ↔ a * x + b * y = c := by
  have factor : a * x + b * y = g a b * (A a b * x + B a b * y) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← factor_left, ← factor_right]
  rw [factor]
  by_cases hd : g a b ∣ c
  · rw [solve, if_pos hd, represents_some]
    have he : g a b * (c / g a b) = c := by
      rw [mul_comm, Int.ediv_mul_cancel hd]
    change (∃ t : ℤ, u a b * (c / g a b) + B a b * t = x ∧
      v a b * (c / g a b) + (-A a b) * t = y) ↔ _
    rw [primitive _ _ _ _ _ _ _ (Bezout.unit a b h)]
    constructor
    · intro hz
      rw [hz, he]
    · intro hz
      exact mul_left_cancel₀ (g_ne_zero a b h) (hz.trans he.symm)
  · rw [solve, if_neg hd]
    exact ⟨fun hf => (represents_none x y hf).elim, fun hz =>
      (hd ⟨_, hz.symm⟩).elim⟩

end Q472.Lattice.Binary
