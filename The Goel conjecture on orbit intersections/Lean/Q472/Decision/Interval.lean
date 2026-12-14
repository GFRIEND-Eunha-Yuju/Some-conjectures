import Mathlib

/-!
Section 3. Once the lattice solver returns an integral line, each coordinate
bound cuts out a closed ray, the whole line, or the empty set in the parameter.
If the polynomial tests are identities, this decides the entire branch.
-/

namespace Q472.Decision.Interval

/-- The inclusive endpoint of a ray. A constant constraint uses 0 as a trial point. -/
def endpoint (a b L : ℤ) : ℤ :=
  if 0 < b then -((a - L) / b)
  else if b < 0 then (a - L) / (-b)
  else 0

theorem lower_iff (a b L t : ℤ) (hb : 0 < b) :
    L ≤ a + b * t ↔ endpoint a b L ≤ t := by
  have flip : -((a - L) / b) ≤ t ↔ -t ≤ (a - L) / b := by omega
  rw [endpoint, ite_eq_left hb, flip, Int.le_ediv_iff_mul_le hb]
  constructor <;> intro h <;> linarith only [h]

theorem upper_iff (a b L t : ℤ) (hb : b < 0) :
    L ≤ a + b * t ↔ t ≤ endpoint a b L := by
  rw [endpoint, ite_eq_right (not_lt.mpr hb.le), ite_eq_left hb,
    Int.le_ediv_iff_mul_le (neg_pos.mpr hb)]
  constructor <;> intro h <;> linarith only [h]

private theorem shape (a b L : ℤ) :
    (∀ t : ℤ, L ≤ a + b * t ↔ endpoint a b L ≤ t) ∨
    (∀ t : ℤ, L ≤ a + b * t ↔ t ≤ endpoint a b L) ∨
    (∀ t : ℤ, L ≤ a + b * t ↔ L ≤ a) := by
  rcases lt_trichotomy b 0 with h | h | h
  · exact Or.inr (Or.inl (fun t => upper_iff a b L t h))
  · exact Or.inr (Or.inr (by simp [h]))
  · exact Or.inl (fun t => lower_iff a b L t h)

/-- Test the two endpoints and 0. There is no search out to a numerical cutoff. -/
def intersects (a b c d L R : ℤ) : Bool :=
  decide ((L ≤ a + b * 0 ∧ R ≤ c + d * 0) ∨
    (L ≤ a + b * endpoint a b L ∧ R ≤ c + d * endpoint a b L) ∨
    (L ≤ a + b * endpoint c d R ∧ R ≤ c + d * endpoint c d R))

theorem intersects_iff (a b c d L R : ℤ) :
    intersects a b c d L R = true ↔ ∃ t : ℤ, L ≤ a + b * t ∧ R ≤ c + d * t := by
  rw [intersects, decide_eq_true_eq]
  constructor
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨endpoint a b L, h⟩
    · exact ⟨endpoint c d R, h⟩
  · rintro ⟨t, ht⟩
    rcases shape a b L with h | h | h <;>
      rcases shape c d R with k | k | k <;>
      simp only [h, k] at ht ⊢ <;> omega

end Q472.Decision.Interval
