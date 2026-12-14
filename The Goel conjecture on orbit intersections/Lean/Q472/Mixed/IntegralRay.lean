import Mathlib

/-!
On an identity progression in §4, integrality is periodic after a finite
prefix. Sampling every two periods squares the slope. Three observations
suffice for an integral affine sequence with nonnegative slope.
The third comparison detects unbounded increase even when all three values
are negative. A zero slope can cause a single increase followed by stasis.
-/

namespace Q472.Mixed.IntegralRay

theorem three_values {x : ℕ → ℚ} {a b : ℚ} (ha : 0 ≤ a)
    (hx : ∀ n, x (n + 1) = a * x n + b)
    (hint : ∀ n, ∃ z : ℤ, (z : ℚ) = x n) :
    (∃ n, 0 ≤ x n) ↔ 0 ≤ x 0 ∨ 0 ≤ x 1 ∨ x 1 < x 2 := by
  have hdiff (n : ℕ) : x (n + 2) - x (n + 1) = a * (x (n + 1) - x n) := by
    rw [hx (n + 1), hx n]
    ring
  constructor
  · rintro ⟨n, hn⟩
    by_cases h₀ : 0 ≤ x 0
    · exact Or.inl h₀
    right
    by_cases h₁ : 0 ≤ x 1
    · exact Or.inl h₁
    right
    by_contra h
    have hdown (k : ℕ) : x (k + 2) ≤ x (k + 1) := by
      induction k with
      | zero => exact le_of_not_gt h
      | succ k ih =>
        apply sub_nonpos.mp
        rw [hdiff (k + 1)]
        exact mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr ih)
    have hbound (k : ℕ) : x (k + 1) ≤ x 1 := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (hdown k).trans ih
    cases n with
    | zero => exact h₀ hn
    | succ n => exact h₁ (hn.trans (hbound n))
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    have hpos : 0 < a := by
      rcases ha.eq_or_lt with e | e
      · have hd := hdiff 0
        rw [← e, zero_mul] at hd
        exact False.elim ((ne_of_gt (sub_pos.mpr h)) hd)
      · exact e
    have hup (k : ℕ) : x (k + 1) < x (k + 2) := by
      induction k with
      | zero => exact h
      | succ k ih =>
        apply sub_pos.mp
        rw [hdiff (k + 1)]
        exact mul_pos hpos (sub_pos.mpr ih)
    have hgap (k : ℕ) : x (k + 1) + 1 ≤ x (k + 2) := by
      obtain ⟨u, hu⟩ := hint (k + 1)
      obtain ⟨v, hv⟩ := hint (k + 2)
      have hlt := hup k
      rw [← hu, ← hv] at hlt ⊢
      have huv : u < v := by exact_mod_cast hlt
      exact_mod_cast (show u + 1 ≤ v by omega)
    have hbound (k : ℕ) : x 1 + (k : ℚ) ≤ x (k + 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact (add_le_add ih (le_refl (1 : ℚ))).trans (hgap k)
    obtain ⟨z, hz⟩ := hint 1
    refine ⟨z.natAbs + 1, le_trans ?_ (hbound z.natAbs)⟩
    rw [← hz]
    have hcast : (0 : ℚ) ≤ ((z + (z.natAbs : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast (show 0 ≤ z + (z.natAbs : ℤ) by omega)
    simpa only [Int.cast_add, Int.cast_natCast] using hcast

theorem affine_shift {x : ℕ → ℚ} {a b : ℚ}
    (hx : ∀ n, x (n + 1) = a * x n + b) (p : ℕ) :
    ∃ c : ℚ, ∀ n, x (n + p) = a ^ p * x n + c := by
  induction p with
  | zero => exact ⟨0, fun n => by simp⟩
  | succ p ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨a * c + b, fun n => ?_⟩
    rw [← Nat.add_assoc, hx (n + p), hc n, pow_succ]
    ring

theorem sampled_test {x : ℕ → ℚ} {a b : ℚ}
    (hx : ∀ n, x (n + 1) = a * x n + b) (s p : ℕ)
    (hint : ∀ k : ℕ, ∃ z : ℤ, (z : ℚ) = x (s + (p + p) * k)) :
    (∃ k : ℕ, 0 ≤ x (s + (p + p) * k)) ↔
      0 ≤ x s ∨ 0 ≤ x (s + (p + p)) ∨ x (s + (p + p)) < x (s + (p + p) * 2) := by
  obtain ⟨c, hc⟩ := affine_shift hx p
  have hstep (k : ℕ) : x (s + (p + p) * (k + 1)) =
      (a ^ p) ^ 2 * x (s + (p + p) * k) + (a ^ p * c + c) := by
    rw [Nat.mul_succ, ← Nat.add_assoc s, ← Nat.add_assoc _ p p, hc, hc]
    ring
  simpa only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] using
    (three_values (x := fun k => x (s + (p + p) * k)) (sq_nonneg (a ^ p)) hstep hint)

end Q472.Mixed.IntegralRay
