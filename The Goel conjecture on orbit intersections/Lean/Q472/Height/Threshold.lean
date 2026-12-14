import Q472.Height.Compare
import Q472.Height.Cutoff
import Q472.Height.Ratio

/-!
# Effective square for a repeated side in one minimal block

Section 3. The projective height estimate for a nondegenerate block in
terms of its radical is an external number-theoretic input. The integer
constants C and D can be chosen using rational majorants and strictly
positive rational minorants. Only these integers enter the search.
-/

namespace Q472.Height.Threshold

/-- The search bound on both indices for one ordered choice of side. -/
def bound (C D : ℕ) : ℕ := (4 * (C * (D + 1))) ^ 2

private theorem one_le_log_factor (N : ℕ) : 1 ≤ 1 + Real.log ((N : ℝ) + 2) := by
  apply le_add_of_nonneg_right
  apply Real.log_nonneg
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

/-- An affine comparison and a logarithmic bound on one index suffice. -/
theorem box {n m C D : ℕ} (hC : 0 < C) (hcomp : m ≤ C * (n + 1))
    (hn : (n : ℝ) ≤ (D : ℝ) * (1 + Real.log (((max n m : ℕ) : ℝ) + 2))) :
    max n m ≤ bound C D := by
  have hmax : max n m ≤ C * (n + 1) := by
    refine max_le ?_ hcomp
    calc
      n ≤ n + 1 := Nat.le_succ n
      _ = 1 * (n + 1) := (one_mul _).symm
      _ ≤ C * (n + 1) := Nat.mul_le_mul_right _ hC
  unfold bound
  apply Cutoff.log_cutoff
  calc
    ((max n m : ℕ) : ℝ) ≤ (C : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast hmax
    _ ≤ (C : ℝ) * ((D : ℝ) * (1 + Real.log (((max n m : ℕ) : ℝ) + 2)) +
        (1 + Real.log (((max n m : ℕ) : ℝ) + 2))) :=
      mul_le_mul_of_nonneg_left (add_le_add hn (one_le_log_factor (max n m))) (by positivity)
    _ = ((C * (D + 1) : ℕ) : ℝ) * (1 + Real.log (((max n m : ℕ) : ℝ) + 2)) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

/-- Combine the radical, coefficient and projective height estimates. -/
theorem scale {n D : ℕ} {r δ H R V W E L u v : ℝ}
    (hδ : 0 < δ) (hr : δ ≤ r)
    (hL : 1 ≤ L) (hV : 0 ≤ V)
    (hR : R ≤ W * L) (hH : H ≤ V * (1 + R))
    (hu : u ≤ E * L) (hv : v ≤ E * L)
    (hterm : (n : ℝ) * r ≤ H + u + v)
    (hD : V * (1 + W) + E + E ≤ (D : ℝ) * δ) :
    (n : ℝ) ≤ (D : ℝ) * L := by
  refine le_of_mul_le_mul_right ?_ hδ
  calc
    (n : ℝ) * δ ≤ (n : ℝ) * r := mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ H + u + v := hterm
    _ ≤ V * (L + W * L) + E * L + E * L :=
      add_le_add (add_le_add (hH.trans
        (mul_le_mul_of_nonneg_left (add_le_add hL hR) hV)) hu) hv
    _ = (V * (1 + W) + E + E) * L := by ring
    _ ≤ ((D : ℝ) * δ) * L := mul_le_mul_of_nonneg_right hD (by linarith)
    _ = (D : ℝ) * L * δ := by ring

/-- Two distinct roots on one side in a single nondegenerate block give a
bounded solution. Exchange the two indices for the opposite side. -/
theorem repeated_side {G : Type*} [CommGroup G] (h : G → ℝ)
    (hmul : ∀ x y, h (x * y) ≤ h x + h y) (hinv : ∀ x, h x⁻¹ = h x)
    (hpow : ∀ x (k : ℕ), h (x ^ k) = (k : ℝ) * h x)
    (x y p q : G) {n m C D : ℕ} {a b c d A δ H R V W E : ℝ}
    (hC : 0 < C) (ha : 0 < a) (hb : b + d ≤ a * C) (hc : c ≤ a * C)
    (hl : a * m - b ≤ A) (hu : A ≤ c * n + d)
    (hδ : 0 < δ) (hr : δ ≤ h (x / y))
    (hV : 0 ≤ V)
    (hR : R ≤ W * (1 + Real.log (((max n m : ℕ) : ℝ) + 2)))
    (hH : H ≤ V * (1 + R))
    (hproj : h ((p * x ^ n) / (q * y ^ n)) ≤ H)
    (hp : h p ≤ E * (1 + Real.log (((max n m : ℕ) : ℝ) + 2)))
    (hq : h q ≤ E * (1 + Real.log (((max n m : ℕ) : ℝ) + 2)))
    (hD : V * (1 + W) + E + E ≤ (D : ℝ) * δ) :
    max n m ≤ bound C D := by
  apply box hC (Compare.index_le ha hb hc hl hu)
  have hterm : (n : ℝ) * h (x / y) ≤ H + h p + h q :=
    (Ratio.ratio_bound h hmul hinv hpow x y p q n).trans
      (add_le_add (add_le_add hproj le_rfl) le_rfl)
  exact scale hδ hr (one_le_log_factor (max n m)) hV hR hH hp hq hterm hD

end Q472.Height.Threshold
