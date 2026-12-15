import Mathlib.Data.Set.Function
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Q478.Branch

variable {K : Type*} [Field K]

def surfaceEquation (s u z : K) : K :=
  z ^ 2 - (u - 3) ^ 2 * (1 - 4 * s)

theorem surface_first_order (s u z a b c h : K) :
    surfaceEquation (s + h*a) (u + h*b) (z + h*c) =
      surfaceEquation s u z +
      h * (4 * (u-3)^2 * a - 2 * (u-3) * (1-4*s) * b + 2*z*c) +
      h^2 * (c^2 - b^2 * (1-4*s) + 8*a*b*(u-3) + 4*h*a*b^2) := by
  unfold surfaceEquation
  ring

variable [CharZero K]

/-- Pointwise Jacobian equations on the ambient affine chart. -/
theorem surface_jacobian_iff (s u z : K) :
    (surfaceEquation s u z = 0 ∧ 4 * (u-3)^2 = 0 ∧
      -2 * (u-3) * (1-4*s) = 0 ∧ 2*z = 0) ↔ u = 3 ∧ z = 0 := by
  constructor
  · rintro ⟨_, hu, _, hz⟩
    have hsq := (mul_eq_zero.mp hu).resolve_left (by norm_num)
    rw [pow_two] at hsq
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id),
      (mul_eq_zero.mp hz).resolve_left (by norm_num)⟩
  · rintro ⟨rfl, rfl⟩
    simp [surfaceEquation]

theorem surface_chart_not_injective :
    ¬ Set.InjOn (fun p : K × K =>
      (p.1 * (1-p.1), p.2, (p.2-3) * (2*p.1-1)))
      {p | p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} := by
  intro hinj
  have heq : ((2, 3) : K × K) = (-1, 3) := by
    apply hinj
    · change (2 : K) ≠ 0 ∧ (2 : K) ≠ 1 ∧ (3 : K) ≠ 0 ∧ (3 : K) ≠ 1
      norm_num
    · change (-1 : K) ≠ 0 ∧ (-1 : K) ≠ 1 ∧ (3 : K) ≠ 0 ∧ (3 : K) ≠ 1
      norm_num
    · norm_num
  norm_num at heq

end Q478.Branch
