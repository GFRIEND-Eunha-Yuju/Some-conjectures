import Mathlib

namespace Q473.Polar

/-- Choose one more prime than the given point bound and record their maximum. -/
theorem exists_polar_primes (C : ℕ) :
    ∃ (p : Fin (C + 1) → ℕ) (P : ℕ), Function.Injective p ∧
      (∀ i, Nat.Prime (p i)) ∧ (∀ i, p i % 4 = 1) ∧
      (∀ i, p i ≤ P) ∧ (∃ i, p i = P) := by
  have hinf : Set.Infinite {p : ℕ | Nat.Prime p ∧ Nat.ModEq 4 p 1} :=
    Nat.frequently_atTop_iff_infinite.1 (Nat.frequently_atTop_modEq_one (k := 4) (by decide))
  let e := Set.Infinite.natEmbedding _ hinf
  let p : Fin (C + 1) → ℕ := fun i => (e i.val).val
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  refine ⟨p, p j, ?_, fun i => (e i.val).property.1, fun i => (e i.val).property.2,
    fun i => hj i (Finset.mem_univ i), j, rfl⟩
  intro i k h
  exact Fin.ext (e.injective (Subtype.ext h))

/-- One Newton step over the integers. The identity for twice the chosen
integer gives the second congruence as well. -/
private theorem lift_polar_root {p y b : ℤ} (hy : p ∣ y ^ 2 + 1)
    (hb : 2 * b = p ^ 2 + 1) :
    ∃ a c : ℤ, p ^ 2 ∣ a ^ 2 + 1 ∧ p ^ 2 ∣ 2 * a * c + 1 := by
  obtain ⟨k, hk⟩ := hy
  let a := y * (1 + b * (y ^ 2 + 1))
  have ha : p ^ 2 ∣ a ^ 2 + 1 := by
    refine ⟨(2 * b + b ^ 2 * y ^ 2) * k ^ 2 - p * k, ?_⟩
    calc
      a ^ 2 + 1 = (2 * b + b ^ 2 * y ^ 2) * (y ^ 2 + 1) ^ 2
          + (1 - 2 * b) * (y ^ 2 + 1) := by unfold a; ring
      _ = _ := by rw [hk, hb]; ring
  refine ⟨a, b * a, ha, ?_⟩
  calc
    p ^ 2 ∣ (a ^ 2 + 1) + p ^ 2 * a ^ 2 := dvd_add ha (dvd_mul_right _ _)
    _ = 2 * a * (b * a) + 1 := by rw [show p ^ 2 = 2 * b - 1 by omega]; ring

/-- The two integral coefficients in the fourfold polarization construction. -/
theorem exists_polar_coefficients {p : ℕ} (hp : Nat.Prime p) (h4 : p % 4 = 1) :
    ∃ a c : ℤ, (p : ℤ) ^ 2 ∣ a ^ 2 + 1 ∧ (p : ℤ) ^ 2 ∣ 2 * a * c + 1 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective x
  have hroot : (p : ℤ) ∣ y ^ 2 + 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_add, Int.cast_pow, Int.cast_one, hy, pow_two, ← hx, neg_add_cancel]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (p : ℤ) = 2 * m + 1 := ⟨(p : ℤ) / 2, by omega⟩
  apply lift_polar_root (b := 2 * m ^ 2 + 2 * m + 1) hroot
  rw [hm]
  ring

end Q473.Polar
