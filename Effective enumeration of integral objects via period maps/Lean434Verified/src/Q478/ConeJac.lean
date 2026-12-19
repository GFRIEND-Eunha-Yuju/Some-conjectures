import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Q478.Cone

/-- The only vanishing linear combination of the two Jacobian rows
at a nonvertex point of the cone is the trivial one. -/
theorem coneJacobian_independent {K : Type*} [Field K] [CharZero K]
    {a b c d : K} (hc : c^2 = a^2 + b^2) (hd : d^2 = a^2 + 2*b^2)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (u v : K) (ha : u*(-2*a)+v*(-2*a)=0)
    (hb : u*(-2*b)+v*(-4*b)=0) (hu : u*(2*c)=0) (hv : v*(2*d)=0) :
    u=0 ∧ v=0 := by
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_cases h : a = 0
    · right
      intro k
      have cz : c = 0 := by simpa [h, k, pow_two] using hc
      have dz : d = 0 := by simpa [h, k, pow_two] using hd
      simp [h, k, cz, dz] at hne
    · exact Or.inl h
  have two : (2 : K) ≠ 0 := by norm_num
  have four : (4 : K) ≠ 0 := by norm_num
  by_cases zu : u = 0
  · refine ⟨zu, ?_⟩
    rcases hab with h | h
    · simpa [zu, mul_eq_zero, two, h] using ha
    · simpa [zu, mul_eq_zero, four, h] using hb
  by_cases zv : v = 0
  · refine ⟨?_, zv⟩
    rcases hab with h | h
    · simpa [zv, mul_eq_zero, two, h] using ha
    · simpa [zv, mul_eq_zero, two, h] using hb
  have cz : c = 0 := by simpa [mul_eq_zero, zu, two] using hu
  have dz : d = 0 := by simpa [mul_eq_zero, zv, two] using hv
  rw [cz] at hc
  rw [dz] at hd
  have bz : b^2 = 0 := by linear_combination hc - hd
  have az : a^2 = 0 := by linear_combination hd - 2 * hc
  simp [pow_two, mul_eq_zero] at az bz
  simp [az, bz] at hab

end Q478.Cone
