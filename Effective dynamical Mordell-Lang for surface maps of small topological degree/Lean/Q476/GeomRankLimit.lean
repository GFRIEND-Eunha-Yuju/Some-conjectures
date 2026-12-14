import Mathlib
import Q476.GeomHilbert
import Q476.GeomKernelHilbert

/-! Leading coefficients of Hilbert functions under coordinate projections.
The two dimension bounds are inputs.  The argument also applies to rays
parallel to a coordinate face whenever the fixed coordinates are large enough. -/

namespace Q476.GeomRankLimit

def HasLeading (U : ℕ → ℕ) (u : ℝ) : Prop :=
  ∃ l c : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (U n : ℝ) = u * (n : ℝ) ^ 2 + l * n + c

theorem HasLeading.shift {U : ℕ → ℕ} {u : ℝ} (hu : HasLeading U u) (c : ℕ) :
    HasLeading (fun n => U (n + c)) u := by
  obtain ⟨l, a, N, h⟩ := hu
  refine ⟨2 * u * c + l, u * (c : ℝ) ^ 2 + l * c + a, N, ?_⟩
  intro n hn
  change (U (n + c) : ℝ) = _
  rw [h (n + c) (by omega), Nat.cast_add]
  ring

theorem HasLeading.scale {U : ℕ → ℕ} {u : ℝ} (hu : HasLeading U u) (r : ℕ) :
    HasLeading (fun n => r * U n) ((r : ℝ) * u) := by
  obtain ⟨l, a, N, h⟩ := hu
  refine ⟨r * l, r * a, N, ?_⟩
  intro n hn
  change ((r * U n : ℕ) : ℝ) = _
  rw [Nat.cast_mul, h n hn]
  ring

theorem HasLeading.mono {U W : ℕ → ℕ} {u w : ℝ}
    (hu : HasLeading U u) (hw : HasLeading W w)
    (bound : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → U n ≤ W n) : u ≤ w := by
  obtain ⟨l, a, Nu, hU⟩ := hu
  obtain ⟨s, b, Nw, hW⟩ := hw
  obtain ⟨N, h⟩ := bound
  by_contra! hgt
  obtain ⟨M, positive⟩ := GeomHilbert.eventually_positive_quadratic
    (u - w) (l - s) (a - b) (sub_pos.mpr hgt)
  let n := M + N + Nu + Nw
  have hcmp : (U n : ℝ) ≤ (W n : ℝ) := Nat.cast_le.mpr (h n (by unfold n; omega))
  rw [hU n (by unfold n; omega), hW n (by unfold n; omega)] at hcmp
  linarith only [hcmp, positive n (by unfold n; omega)]

/-- The fixed shift in the upper estimate costs no quadratic term. -/
theorem leading_of_rank_bounds (U W : ℕ → ℕ) (rank shift : ℕ) (u w : ℝ)
    (hu : HasLeading U u) (hw : HasLeading W w)
    (bounds : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      rank * U n ≤ W n ∧ W n ≤ rank * U (n + shift)) :
    w = (rank : ℝ) * u := by
  obtain ⟨N, h⟩ := bounds
  apply le_antisymm
  · exact hw.mono ((hu.shift shift).scale rank) ⟨N, fun n hn => (h n hn).2⟩
  · exact (hu.scale rank).mono hw ⟨N, fun n hn => (h n hn).1⟩

def IsQuadraticForm3 (Q : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ xx yy zz xy xz yz : ℝ, ∀ x y z : ℝ,
    Q x y z = xx * x ^ 2 + yy * y ^ 2 + zz * z ^ 2 +
      xy * x * y + xz * x * z + yz * y * z

private theorem coordinate_threshold {N m x i : ℕ}
    (hm : N ≤ m) (hx : 0 < x ∨ N ≤ i) : N ≤ m * x + i := by
  rcases hx with h | h
  · have hmul : m ≤ m * x := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (show 1 ≤ x from h)
    omega
  · omega

/-- The fixed coordinates of a face must lie in the eventual polynomial
region. A varying coordinate may start at zero. -/
theorem hasLeading_ray (H : ℕ → ℕ → ℕ → ℕ) (Q : ℝ → ℝ → ℝ → ℝ)
    (hQ : IsQuadraticForm3 Q) (a b c d : ℝ) (N : ℕ)
    (hilbert : ∀ i j k : ℕ, N ≤ i → N ≤ j → N ≤ k →
      (H i j k : ℝ) = Q i j k + a * i + b * j + c * k + d)
    (x y z i j k : ℕ) (hx : 0 < x ∨ N ≤ i) (hy : 0 < y ∨ N ≤ j)
    (hz : 0 < z ∨ N ≤ k) :
    HasLeading (fun m => H (m * x + i) (m * y + j) (m * z + k)) (Q x y z) := by
  obtain ⟨xx, yy, zz, xy, xz, yz, hform⟩ := hQ
  refine ⟨Q ((x : ℝ) + i) ((y : ℝ) + j) ((z : ℝ) + k) - Q x y z - Q i j k +
    a * x + b * y + c * z, Q i j k + a * i + b * j + c * k + d, N, ?_⟩
  intro m hm
  change (H (m * x + i) (m * y + j) (m * z + k) : ℝ) = _
  rw [hilbert _ _ _ (coordinate_threshold hm hx) (coordinate_threshold hm hy)
    (coordinate_threshold hm hz)]
  push_cast
  simp only [hform]
  ring

/-- Three coordinate axes and the three pairwise diagonals determine the form. -/
theorem interpolate_faces (Q : ℝ → ℝ → ℝ → ℝ) (hQ : IsQuadraticForm3 Q)
    (x y z : ℝ) :
    Q x y z =
      x * (x - y - z) * Q 1 0 0 + y * (y - x - z) * Q 0 1 0 +
      z * (z - x - y) * Q 0 0 1 + x * y * Q 1 1 0 +
      x * z * Q 1 0 1 + y * z * Q 0 1 1 := by
  obtain ⟨xx, yy, zz, xy, xz, yz, hform⟩ := hQ
  simp only [hform]
  ring

/-- The first, second and third projections have ranks 1, b and b².
The last pair projects with rank b onto the graph of one iterate. -/
theorem graphQuadratic_of_faces (Q : ℝ → ℝ → ℝ → ℝ) (b S d₁ d₂ r : ℝ)
    (hQ : IsQuadraticForm3 Q)
    (h0 : Q 1 0 0 = S / 2)
    (h1 : Q 0 1 0 = b * (S / 2))
    (h2 : Q 0 0 1 = b ^ 2 * (S / 2))
    (h01 : Q 1 1 0 = (1 + b) * S / 2 + d₁)
    (h02 : Q 1 0 1 = (1 + b ^ 2) * S / 2 + d₂)
    (h12 : Q 0 1 1 = b * Q 1 1 0) :
    Q b r 1 = GeomKernelHilbert.graphQuadratic b S d₁ d₂ r := by
  rw [interpolate_faces Q hQ b r 1, h12, h01, h02, h0, h1, h2]
  unfold GeomKernelHilbert.graphQuadratic
  ring

end Q476.GeomRankLimit
