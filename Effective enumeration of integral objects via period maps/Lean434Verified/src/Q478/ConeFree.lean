import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Q478.Cone

variable {K : Type*} [Field K] [CharZero K]

theorem projective_no_fixed {a b c d : K}
    (hc : c^2 = a^2 + b^2) (hd : d^2 = a^2 + 2*b^2)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (r : K) (ha : r*a = a) (hb : r*b = b)
    (hc' : r*c = -c) (hd' : r*d = -d) : False := by
  by_cases hr : r = 1
  · subst r
    have cz : c = 0 := by
      apply (mul_eq_zero.mp (show (2 : K)*c = 0 by linear_combination hc')).resolve_left
      norm_num
    have dz : d = 0 := by
      apply (mul_eq_zero.mp (show (2 : K)*d = 0 by linear_combination hd')).resolve_left
      norm_num
    subst c
    subst d
    have bz : b = 0 := by
      have h : b*b = 0 := by linear_combination hc - hd
      exact (mul_eq_zero.mp h).elim id id
    subst b
    have az : a = 0 := by
      have h : a*a = 0 := by linear_combination -hc
      exact (mul_eq_zero.mp h).elim id id
    simp [az] at hne
  · have az : a = 0 :=
      (mul_eq_zero.mp (show (r-1)*a = 0 by linear_combination ha)).resolve_left
        (sub_ne_zero.mpr hr)
    have bz : b = 0 :=
      (mul_eq_zero.mp (show (r-1)*b = 0 by linear_combination hb)).resolve_left
        (sub_ne_zero.mpr hr)
    have cz : c = 0 := by simpa [az, bz, sq] using hc
    have dz : d = 0 := by simpa [az, bz, sq] using hd
    simp [az, bz, cz, dz] at hne

/-- The direction map on the tautological bundle, or its pullback to an
invariant open in a product, is expressed using homogeneous representatives.
The identification of the geometric blowup with this bundle is external. -/
theorem blowup_no_fixed {X : Type*} (σ : X → X) (a b c d : X → K)
    (hc : ∀ x, (c x)^2 = (a x)^2 + (b x)^2)
    (hd : ∀ x, (d x)^2 = (a x)^2 + 2*(b x)^2)
    (hne : ∀ x, a x ≠ 0 ∨ b x ≠ 0 ∨ c x ≠ 0 ∨ d x ≠ 0)
    (equivariant : ∀ x, ∃ r : K, r*a (σ x) = a x ∧ r*b (σ x) = b x ∧
      r*c (σ x) = -c x ∧ r*d (σ x) = -d x)
    (x : X) : σ x ≠ x := by
  intro hx
  obtain ⟨r, h⟩ := equivariant x
  rw [hx] at h
  exact projective_no_fixed (hc x) (hd x) (hne x) r h.1 h.2.1 h.2.2.1 h.2.2.2

end Q478.Cone
