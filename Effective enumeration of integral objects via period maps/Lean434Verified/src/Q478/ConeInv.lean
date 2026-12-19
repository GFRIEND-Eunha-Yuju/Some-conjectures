import Mathlib

namespace Q478.Cone

open Polynomial

variable {R : Type*} [CommRing R]

/-- Reduction modulo the quadratic relation t² = t - s. -/
theorem vertex_decomposition (p : R[X]) :
    ∃ a b : R[X], p = a.comp (X * (1 - X)) + X * b.comp (X * (1 - X)) := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    obtain ⟨a, b, ha⟩ := hp
    obtain ⟨c, d, hc⟩ := hq
    refine ⟨a + c, b + d, ?_⟩
    rw [ha, hc, add_comp, add_comp]
    ring
  · intro n r
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero => exact ⟨C r, 0, by simp⟩
    | succ n ih =>
      obtain ⟨a, b, h⟩ := ih
      refine ⟨-(X * b), a + b, ?_⟩
      rw [pow_succ, ← mul_assoc, h, neg_comp, mul_comp, X_comp, add_comp]
      ring

theorem vertex_parameter_fixed (a : R[X]) :
    (a.comp (X * (1 - X))).comp (1 - X) = a.comp (X * (1 - X)) := by
  rw [comp_assoc, mul_comp, sub_comp, one_comp, X_comp]
  congr 1
  ring

variable [IsDomain R]

theorem vertex_invariants (p : R[X]) :
    p.comp (1 - X) = p ↔ ∃ a : R[X], p = a.comp (X * (1 - X)) := by
  constructor
  · intro hp
    obtain ⟨a, b, h⟩ := vertex_decomposition p
    rw [h, add_comp, mul_comp, X_comp, vertex_parameter_fixed,
      vertex_parameter_fixed] at hp
    have hn : (1 - X : R[X]) - X ≠ 0 := by
      intro he
      have := congrArg (Polynomial.eval (0 : R)) he
      simp at this
    have hb : b.comp (X * (1 - X)) = 0 := by
      apply (mul_eq_zero.mp (_ : ((1 - X : R[X]) - X) * b.comp (X * (1 - X)) = 0)).resolve_left hn
      rw [sub_mul, sub_eq_zero]
      exact add_left_cancel hp
    exact ⟨a, by rw [h, hb, mul_zero, add_zero]⟩
  · rintro ⟨a, rfl⟩
    exact vertex_parameter_fixed a

/-- Fractions in the localization at s, represented in any ambient field.
The exponent of the denominator can be retained on descent. -/
theorem vertex_localized_invariants {K : Type*} [Field K]
    (ι : R[X] →+* K) (hi : Function.Injective ι) (p : R[X]) (n : ℕ) :
    ι (p.comp (1 - X)) / ι (X * (1 - X)) ^ n =
      ι p / ι (X * (1 - X)) ^ n ↔
    ∃ a : R[X], ι p / ι (X * (1 - X)) ^ n =
      ι (a.comp (X * (1 - X))) / ι (X * (1 - X)) ^ n := by
  have hn : (1 - X : R[X]) ≠ 0 := by
    intro he
    have := congrArg (Polynomial.eval (0 : R)) he
    simp at this
  have hs : ι (X * (1 - X)) ≠ 0 := by
    intro he
    exact mul_ne_zero X_ne_zero hn (hi (he.trans (map_zero ι).symm))
  have cancel (u v : R[X]) :
      ι u / ι (X * (1 - X)) ^ n = ι v / ι (X * (1 - X)) ^ n ↔ u = v := by
    rw [div_eq_div_iff (pow_ne_zero n hs) (pow_ne_zero n hs)]
    exact ⟨fun h => hi (mul_right_cancel₀ (pow_ne_zero n hs) h),
      fun h => by rw [h]⟩
  simp only [cancel, vertex_invariants]

end Q478.Cone
