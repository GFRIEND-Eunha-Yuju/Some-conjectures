import Mathlib
import Q476.GeomRankLimit

/-! One block of standard monomials on the triple product.  Of the five
permitted free variables, one per factor pays for the three degree
constraints.  At most two further variables contribute to the polynomial. -/

namespace Q476.GeomCellPolynomial

open GeomRankLimit

private theorem factor_one (n d : ℕ) :
    (Nat.choose (n - d + 1 - 1) (1 - 1) : ℝ) = 1 := by
  simp

private theorem factor_two {n d : ℕ} (hd : d ≤ n) :
    (Nat.choose (n - d + 2 - 1) (2 - 1) : ℝ) = (n : ℝ) + (1 - (d : ℝ)) := by
  rw [show (2 - 1 : ℕ) = 1 by decide, show n - d + 2 - 1 = n - d + 1 by omega,
    Nat.choose_one_right, Nat.cast_add, Nat.cast_sub hd, Nat.cast_one]
  ring

private theorem factor_three {n d : ℕ} (hd : d ≤ n) :
    (Nat.choose (n - d + 3 - 1) (3 - 1) : ℝ) =
      ((n : ℝ) - d + 2) * ((n : ℝ) - d + 1) / 2 := by
  rw [show (3 - 1 : ℕ) = 2 by decide, show n - d + 3 - 1 = n - d + 2 by omega]
  have h := (Nat.descFactorial_eq_factorial_mul_choose (n - d + 2) 2).symm
  change 2 * Nat.choose (n - d + 2) 2 =
    (n - d + 2 - 1) * Nat.descFactorial (n - d + 2) 1 at h
  rw [Nat.descFactorial_one, show n - d + 2 - 1 = n - d + 1 by omega] at h
  have hc := congrArg (fun t : ℕ => (t : ℝ)) h
  push_cast [Nat.cast_sub hd] at hc
  linarith only [hc]

private theorem free_counts (x y z : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hsize : x + y + z ≤ 5) :
      (x = 1 ∧ y = 1 ∧ z = 1) ∨
      (x = 2 ∧ y = 1 ∧ z = 1) ∨
      (x = 1 ∧ y = 2 ∧ z = 1) ∨
      (x = 1 ∧ y = 1 ∧ z = 2) ∨
      (x = 3 ∧ y = 1 ∧ z = 1) ∨
      (x = 1 ∧ y = 3 ∧ z = 1) ∨
      (x = 1 ∧ y = 1 ∧ z = 3) ∨
      (x = 2 ∧ y = 2 ∧ z = 1) ∨
      (x = 2 ∧ y = 1 ∧ z = 2) ∨
      (x = 1 ∧ y = 2 ∧ z = 2) := by
  have hx' : x ≤ 3 := by omega
  have hy' : y ≤ 3 := by omega
  have hz' : z ≤ 3 := by omega
  interval_cases x <;> interval_cases y <;> interval_cases z <;> first | decide | omega

private theorem package_cell (f d : Fin 3 → ℕ) (xx yy zz xy xz yz a b c e : ℝ)
    (h : ∀ n : Fin 3 → ℕ, (∀ i, d i ≤ n i) →
      ((∏ i, Nat.choose (n i - d i + f i - 1) (f i - 1) : ℕ) : ℝ) =
        xx * (n 0 : ℝ) ^ 2 + yy * (n 1 : ℝ) ^ 2 + zz * (n 2 : ℝ) ^ 2 +
        xy * n 0 * n 1 + xz * n 0 * n 2 + yz * n 1 * n 2 +
        a * n 0 + b * n 1 + c * n 2 + e) :
    ∃ Q : ℝ → ℝ → ℝ → ℝ, IsQuadraticForm3 Q ∧ ∃ a b c e : ℝ,
      ∀ n : Fin 3 → ℕ, (∀ i, d i ≤ n i) →
        ((∏ i, Nat.choose (n i - d i + f i - 1) (f i - 1) : ℕ) : ℝ) =
          Q (n 0) (n 1) (n 2) + a * n 0 + b * n 1 + c * n 2 + e := by
  exact ⟨fun x y z => xx * x ^ 2 + yy * y ^ 2 + zz * z ^ 2 +
    xy * x * y + xz * x * z + yz * y * z,
    ⟨xx, yy, zz, xy, xz, yz, fun _ _ _ => rfl⟩, a, b, c, e, h⟩

set_option maxHeartbeats 600000 in
/-- The block formula is valid as soon as all offsets are reached. -/
theorem cell_polynomial (f d : Fin 3 → ℕ) (hf : ∀ i, 1 ≤ f i) (hsize : ∑ i, f i ≤ 5) :
    ∃ Q : ℝ → ℝ → ℝ → ℝ, IsQuadraticForm3 Q ∧ ∃ a b c e : ℝ,
      ∀ n : Fin 3 → ℕ, (∀ i, d i ≤ n i) →
        ((∏ i, Nat.choose (n i - d i + f i - 1) (f i - 1) : ℕ) : ℝ) =
          Q (n 0) (n 1) (n 2) + a * n 0 + b * n 1 + c * n 2 + e := by
  rw [Fin.sum_univ_three] at hsize
  rcases free_counts (f 0) (f 1) (f 2) (hf 0) (hf 1) (hf 2) hsize with
    h | h | h | h | h | h | h | h | h | h
  · obtain ⟨h0, h1, h2⟩ := h
    refine package_cell f d 0 0 0 0 0 0
      0 0 0 1 ?_
    intro n hn
    rw [Fin.prod_univ_three, Nat.cast_mul, Nat.cast_mul, h0, h1, h2,
      factor_one (n 0) (d 0), factor_one (n 1) (d 1), factor_one (n 2) (d 2)]
    ring
  · obtain ⟨h0, h1, h2⟩ := h
    refine package_cell f d 0 0 0 0 0 0
      1 0 0 (1 - (d 0 : ℝ)) ?_
    intro n hn
    rw [Fin.prod_univ_three, Nat.cast_mul, Nat.cast_mul, h0, h1, h2,
      factor_two (hn 0), factor_one (n 1) (d 1), factor_one (n 2) (d 2)]
    ring
  · obtain ⟨h0, h1, h2⟩ := h
    refine package_cell f d 0 0 0 0 0 0
      0 1 0 (1 - (d 1 : ℝ)) ?_
    intro n hn
    rw [Fin.prod_univ_three, Nat.cast_mul, Nat.cast_mul, h0, h1, h2,
      factor_one (n 0) (d 0), factor_two (hn 1), factor_one (n 2) (d 2)]
    ring
  · obtain ⟨h0, h1, h2⟩ := h
    refine package_cell f d 0 0 0 0 0 0
      0 0 1 (1 - (d 2 : ℝ)) ?_
    intro n hn
    rw [Fin.prod_univ_three, Nat.cast_mul, Nat.cast_mul, h0, h1, h2,
      factor_one (n 0) (d 0), factor_one (n 1) (d 1), factor_two (hn 2)]
    ring
  · obtain ⟨h0, h1, h2⟩ := h
    refine package_cell f d (1 / 2) 0 0 0 0 0
      (3 / 2 - (d 0 : ℝ)) 0 0 ((2 - (d 0 : ℝ)) * (1 - (d 0 : ℝ)) / 2) ?_
    intro n hn
    rw [Fin.prod_univ_three, Nat.cast_mul, Nat.cast_mul, h0, h1, h2,
      factor_three (hn 0), factor_one (n 1) (d 1), factor_one (n 2) (d 2)]
    ring
  · obtain ⟨h0, h1, h2⟩ := h
    refine package_cell f d 0 (1 / 2) 0 0 0 0
      0 (3 / 2 - (d 1 : ℝ)) 0 ((2 - (d 1 : ℝ)) * (1 - (d 1 : ℝ)) / 2) ?_
    intro n hn
    rw [Fin.prod_univ_three, Nat.cast_mul, Nat.cast_mul, h0, h1, h2,
      factor_one (n 0) (d 0), factor_three (hn 1), factor_one (n 2) (d 2)]
    ring
  · obtain ⟨h0, h1, h2⟩ := h
    refine package_cell f d 0 0 (1 / 2) 0 0 0
      0 0 (3 / 2 - (d 2 : ℝ)) ((2 - (d 2 : ℝ)) * (1 - (d 2 : ℝ)) / 2) ?_
    intro n hn
    rw [Fin.prod_univ_three, Nat.cast_mul, Nat.cast_mul, h0, h1, h2,
      factor_one (n 0) (d 0), factor_one (n 1) (d 1), factor_three (hn 2)]
    ring
  · obtain ⟨h0, h1, h2⟩ := h
    refine package_cell f d 0 0 0 1 0 0
      (1 - (d 1 : ℝ)) (1 - (d 0 : ℝ)) 0 ((1 - (d 0 : ℝ)) * (1 - (d 1 : ℝ))) ?_
    intro n hn
    rw [Fin.prod_univ_three, Nat.cast_mul, Nat.cast_mul, h0, h1, h2,
      factor_two (hn 0), factor_two (hn 1), factor_one (n 2) (d 2)]
    ring
  · obtain ⟨h0, h1, h2⟩ := h
    refine package_cell f d 0 0 0 0 1 0
      (1 - (d 2 : ℝ)) 0 (1 - (d 0 : ℝ)) ((1 - (d 0 : ℝ)) * (1 - (d 2 : ℝ))) ?_
    intro n hn
    rw [Fin.prod_univ_three, Nat.cast_mul, Nat.cast_mul, h0, h1, h2,
      factor_two (hn 0), factor_one (n 1) (d 1), factor_two (hn 2)]
    ring
  · obtain ⟨h0, h1, h2⟩ := h
    refine package_cell f d 0 0 0 0 0 1
      0 (1 - (d 2 : ℝ)) (1 - (d 1 : ℝ)) ((1 - (d 1 : ℝ)) * (1 - (d 2 : ℝ))) ?_
    intro n hn
    rw [Fin.prod_univ_three, Nat.cast_mul, Nat.cast_mul, h0, h1, h2,
      factor_one (n 0) (d 0), factor_two (hn 1), factor_two (hn 2)]
    ring

end Q476.GeomCellPolynomial
