import Mathlib

namespace Q476.Growth

/-! Transfer to an upper approximation, such as a multiple of log 2.
Only the Northcott argument needs a strictly positive scale. -/

variable {X : Type*} {D : ℕ} {h h' : X → ℝ}

theorem transport_nonneg {p : X}
    (approx : ∀ p : X, (D : ℝ) * h p ≤ h' p ∧ h' p ≤ (D : ℝ) * h p + 2)
    (hp : 0 ≤ h p) : 0 ≤ h' p :=
  (mul_nonneg (Nat.cast_nonneg D) hp).trans (approx p).1

/-- The approximation error enters only at the middle point. -/
theorem transport_recurrence {p q r : X} {b M : ℝ}
    (approx : ∀ p : X, (D : ℝ) * h p ≤ h' p ∧ h' p ≤ (D : ℝ) * h p + 2)
    (hb : 1 ≤ b) (recurrence : (4 * b + 2) * h q - M ≤ h r + b * h p) :
    (4 * b + 2) * h' q - ((D : ℝ) * M + 2 * (4 * b + 2)) ≤ h' r + b * h' p := by
  calc
    _ ≤ (4 * b + 2) * ((D : ℝ) * h q + 2) - ((D : ℝ) * M + 2 * (4 * b + 2)) :=
      sub_le_sub (mul_le_mul_of_nonneg_left (approx q).2 (by linarith only [hb])) le_rfl
    _ = (D : ℝ) * ((4 * b + 2) * h q - M) := by ring
    _ ≤ (D : ℝ) * (h r + b * h p) := mul_le_mul_of_nonneg_left recurrence (Nat.cast_nonneg D)
    _ = (D : ℝ) * h r + b * ((D : ℝ) * h p) := by ring
    _ ≤ h' r + b * h' p :=
      add_le_add (approx r).1 (mul_le_mul_of_nonneg_left (approx p).1 (zero_le_one.trans hb))

/-- The slope at the endpoint is unchanged. -/
theorem transport_endpoint {p q : X} {B C : ℝ}
    (approx : ∀ p : X, (D : ℝ) * h p ≤ h' p ∧ h' p ≤ (D : ℝ) * h p + 2)
    (hB : 0 ≤ B) (endpoint : h q ≤ B * h p + C) :
    h' q ≤ B * h' p + ((D : ℝ) * C + 2) := by
  calc
    h' q ≤ (D : ℝ) * h q + 2 := (approx q).2
    _ ≤ (D : ℝ) * (B * h p + C) + 2 :=
      add_le_add (mul_le_mul_of_nonneg_left endpoint (Nat.cast_nonneg D)) le_rfl
    _ = B * ((D : ℝ) * h p) + ((D : ℝ) * C + 2) := by ring
    _ ≤ B * h' p + ((D : ℝ) * C + 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (approx p).1 hB) le_rfl

theorem transport_upper {p q : X} {K : ℝ}
    (approx : ∀ p : X, (D : ℝ) * h p ≤ h' p ∧ h' p ≤ (D : ℝ) * h p + 2)
    (hK : 1 ≤ K) (hp : 0 ≤ h p) (upper : h q ≤ K * (h p + 1)) :
    h' q ≤ (K * ((D : ℝ) + 1) + 2) * (h' p + 1) := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hp' := transport_nonneg approx hp
  calc
    h' q ≤ K * h' p + ((D : ℝ) * K + 2) :=
      transport_endpoint (p := p) (q := q) (C := K) approx hK₀
        (by simpa only [mul_add, mul_one] using upper)
    _ ≤ K * h' p + ((D : ℝ) * K + 2) + (K + (K * (D : ℝ) + 2) * h' p) :=
      le_add_of_nonneg_right (add_nonneg hK₀ (mul_nonneg (by positivity) hp'))
    _ = (K * ((D : ℝ) + 1) + 2) * (h' p + 1) := by ring

theorem transport_northcott
    (approx : ∀ p : X, (D : ℝ) * h p ≤ h' p ∧ h' p ≤ (D : ℝ) * h p + 2)
    (hD : 0 < D) (northcott : ∀ t : ℝ, {p : X | h p ≤ t}.Finite) :
    ∀ t : ℝ, {p : X | h' p ≤ t}.Finite := by
  intro t
  refine (northcott (t / (D : ℝ))).subset ?_
  intro p hp
  change h p ≤ t / (D : ℝ)
  rw [le_div_iff₀ (show (0 : ℝ) < (D : ℝ) by exact_mod_cast hD), mul_comm]
  exact (approx p).1.trans hp

end Q476.Growth
