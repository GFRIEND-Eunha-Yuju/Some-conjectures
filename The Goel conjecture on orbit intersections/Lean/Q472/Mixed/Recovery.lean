import Mathlib

/-!
Section 4, equation (4). Given a point on the other orbit, recover the only
possible natural index on the polynomial side. The last lemma checks a dual
coordinate supplied by linear algebra on the power-basis coefficients.
-/

namespace Q472.Mixed.Recovery

variable {V : Type*}

theorem hit_iff (P : ℚ → V) (read : V → ℚ) (h : ∀ t, read (P t) = t) (y : V) :
    (∃ n : ℕ, P n = y) ↔
      P (read y) = y ∧ 0 ≤ read y ∧ ∃ z : ℤ, (z : ℚ) = read y := by
  constructor
  · rintro ⟨n, rfl⟩
    rw [h]
    exact ⟨rfl, Nat.cast_nonneg n, (n : ℤ), by simp⟩
  · rintro ⟨hy, hnonneg, z, hz⟩
    rw [← hz] at hnonneg hy
    have hz' : 0 ≤ z := by exact_mod_cast hnonneg
    refine ⟨z.toNat, ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz', hy]

/-- At a hit the reduced denominator is one, so the numerator recovers the
index. A single evaluation at this candidate suffices for every input. -/
theorem hit_iff_candidate (P : ℚ → V) (read : V → ℚ)
    (h : ∀ t, read (P t) = t) (y : V) :
    (∃ n : ℕ, P n = y) ↔ P (read y).num.toNat = y := by
  constructor
  · rintro ⟨n, rfl⟩
    simp [h]
  · exact fun hy => ⟨_, hy⟩

def findIndex? [DecidableEq V] (P : ℚ → V) (read : V → ℚ) (y : V) : Option ℕ :=
  let n := (read y).num.toNat
  if P n = y then some n else none

theorem findIndex?_eq_some_iff [DecidableEq V] (P : ℚ → V) (read : V → ℚ)
    (h : ∀ t, read (P t) = t) (y : V) (n : ℕ) :
    findIndex? P read y = some n ↔ P n = y := by
  constructor
  · simp only [findIndex?]
    split
    · rename_i hc
      intro hsome
      rw [← Option.some.inj hsome]
      exact hc
    · simp
  · intro hp
    subst y
    simp [findIndex?, h]

theorem read_power_sum [AddCommMonoid V] [Module ℚ V]
    (read : V →ₗ[ℚ] ℚ) (coeff : ℕ → V) (s : Finset ℕ) (hmem : 1 ∈ s)
    (hone : read (coeff 1) = 1)
    (hzero : ∀ i ∈ s, i ≠ 1 → read (coeff i) = 0) (t : ℚ) :
    read (∑ i ∈ s, t ^ i • coeff i) = t := by
  rw [map_sum, Finset.sum_eq_single_of_mem 1 hmem]
  · simp [hone]
  · intro i hi hne
    simp [hzero i hi hne]

end Q472.Mixed.Recovery
