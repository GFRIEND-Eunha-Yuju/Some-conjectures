import Mathlib

/-!
Section 3 of Q472. Each linear functional gives an affine lower bound on
one orbit and an affine upper bound on the other. The heights and the
coefficient estimates are inputs. A natural number C certified by the two
coefficient inequalities works for every pair of indices in that direction.
-/

namespace Q472.Height.Compare

theorem index_le {n m C : ℕ} {a b c d H : ℝ}
    (ha : 0 < a) (hb : b + d ≤ a * C) (hc : c ≤ a * C)
    (hl : a * n - b ≤ H) (hu : H ≤ c * m + d) :
    n ≤ C * (m + 1) := by
  have h : (n : ℝ) ≤ (C : ℝ) * ((m : ℝ) + 1) := by
    by_contra hgt
    apply (not_le.mpr (mul_lt_mul_of_pos_left (not_le.mp hgt) ha))
    calc
      a * (n : ℝ) ≤ c * m + d + b := sub_le_iff_le_add.mp (hl.trans hu)
      _ = c * m + (b + d) := by ring
      _ ≤ a * C * m + a * C :=
        add_le_add (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m)) hb
      _ = a * ((C : ℝ) * ((m : ℝ) + 1)) := by ring
  exact_mod_cast h

/-- The two functionals can produce distinct heights H and H'. -/
theorem indices_le {n m C : ℕ} {a b c d H a' b' c' d' H' : ℝ}
    (ha : 0 < a) (hb : b + d ≤ a * C) (hc : c ≤ a * C)
    (hl : a * n - b ≤ H) (hu : H ≤ c * m + d)
    (ha' : 0 < a') (hb' : b' + d' ≤ a' * C) (hc' : c' ≤ a' * C)
    (hl' : a' * m - b' ≤ H') (hu' : H' ≤ c' * n + d') :
    n ≤ C * (m + 1) ∧ m ≤ C * (n + 1) :=
  ⟨index_le ha hb hc hl hu, index_le ha' hb' hc' hl' hu'⟩

theorem max_le {n m C : ℕ} {a b c d H a' b' c' d' H' : ℝ}
    (ha : 0 < a) (hb : b + d ≤ a * C) (hc : c ≤ a * C)
    (hl : a * n - b ≤ H) (hu : H ≤ c * m + d)
    (ha' : 0 < a') (hb' : b' + d' ≤ a' * C) (hc' : c' ≤ a' * C)
    (hl' : a' * m - b' ≤ H') (hu' : H' ≤ c' * n + d') :
    max n m ≤ C * (min n m + 1) := by
  obtain ⟨hn, hm⟩ := indices_le ha hb hc hl hu ha' hb' hc' hl' hu'
  rcases le_total n m with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact hm
  · rw [max_eq_left h, min_eq_right h]
    exact hn

/-- Outside the finite square with side indices 0 through C, both indices
are positive and the smaller one controls the larger multiplicatively. -/
theorem max_le_twice_mul_min {n m C : ℕ}
    (hbound : max n m ≤ C * (min n m + 1)) (hlarge : C < max n m) :
    max n m ≤ 2 * C * min n m := by
  have hpos : 1 ≤ min n m := by
    by_contra h
    have hz : min n m = 0 := by omega
    rw [hz, Nat.zero_add, Nat.mul_one] at hbound
    exact (not_le.mpr hlarge) hbound
  calc
    max n m ≤ C * (min n m + 1) := hbound
    _ ≤ C * (min n m + min n m) := Nat.mul_le_mul_left C (add_le_add le_rfl hpos)
    _ = 2 * C * min n m := by ring

end Q472.Height.Compare
