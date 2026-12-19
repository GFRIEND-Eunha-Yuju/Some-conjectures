import Q478.Twelve

namespace Q478.Twelve

/-- Membership in ℤ[1/2] by clearing a power of two. -/
def InDyadicRing (x : ℚ) : Prop :=
  ∃ (m : ℕ) (a : ℤ), x * 2 ^ m = (a : ℚ)

theorem power_in_ring (n : ℤ) : InDyadicRing ((2 : ℚ)^n) := by
  refine ⟨(-n).toNat, (2 : ℤ)^n.toNat, ?_⟩
  push_cast
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
    show n + ((-n).toNat : ℤ) = (n.toNat : ℤ) by omega, zpow_natCast]

theorem neg_in_ring {x : ℚ} (hx : InDyadicRing x) : InDyadicRing (-x) := by
  obtain ⟨m, a, ha⟩ := hx
  exact ⟨m, -a, by rw [neg_mul, ha, Int.cast_neg]⟩

theorem unit_iff (x : ℚ) :
    (InDyadicRing x ∧ ∃ y : ℚ, InDyadicRing y ∧ x * y = 1) ↔ DyadicUnit x := by
  constructor
  · rintro ⟨⟨m, a, ha⟩, y, ⟨n, b, hb⟩, hxy⟩
    have hab : (a : ℚ) * (b : ℚ) = 2 ^ (m+n) := by
      rw [← ha, ← hb, mul_mul_mul_comm x _ y _, hxy, one_mul, pow_add]
    have hi : a * b = (2 : ℤ) ^ (m+n) := by exact_mod_cast hab
    have hn : a.natAbs * b.natAbs = 2 ^ (m+n) := by
      simpa only [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl]
        using congrArg Int.natAbs hi
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show a.natAbs ∣ 2 ^ (m+n) from ⟨b.natAbs, hn.symm⟩)
    refine ⟨(k : ℤ) - (m : ℤ), ?_⟩
    rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
    rcases Int.natAbs_eq_iff.mp hk with hk' | hk'
    · left
      rw [eq_div_iff (by positivity : (2 : ℚ)^m ≠ 0), ha, hk']
      norm_num
    · right
      rw [← neg_div, eq_div_iff (by positivity : (2 : ℚ)^m ≠ 0), ha, hk']
      norm_num
  · rintro ⟨n, hn⟩
    have h : (2 : ℚ)^n * 2^(-n) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), add_neg_cancel, zpow_zero]
    rcases hn with rfl | rfl
    · exact ⟨power_in_ring n, _, power_in_ring (-n), h⟩
    · exact ⟨neg_in_ring (power_in_ring n), _, neg_in_ring (power_in_ring (-n)),
        by rw [neg_mul_neg, h]⟩

/-- Every integral pair has exactly one representative, with the change
of square root defined by a unit of the same ring. -/
theorem integral_exactly_once (t x : ℚ)
    (h : ∀ z ∈ [t, 1-t, x], InDyadicRing z ∧ ∃ y : ℚ, InDyadicRing y ∧ z*y = 1) :
    ∃! p : ℚ × ℚ, p ∈ representatives ∧ p.1 = t ∧
      ∃ q : ℚ, (InDyadicRing q ∧ ∃ y : ℚ, InDyadicRing y ∧ q*y = 1) ∧ x = p.2*q^2 := by
  have ht := (unit_iff t).mp (h t (by simp))
  have hu := (unit_iff (1-t)).mp (h (1-t) (by simp))
  have hx := (unit_iff x).mp (h x (by simp))
  obtain ⟨a, ha, n, hn⟩ := square_rep x hx
  have hm := (mem_iff t a).mpr ⟨(parameters t).mp ⟨ht,hu⟩, ha⟩
  refine ⟨(t,a), ⟨hm, rfl, (2 : ℚ)^n, (unit_iff _).mpr ⟨n, Or.inl rfl⟩, hn⟩, ?_⟩
  rintro p ⟨hp, hpt, q, ⟨_, y, _, hy⟩, hq⟩
  have hne : q ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hy
    exact zero_ne_one hy
  exact (exactly_once t x ht hu hx).unique
    ⟨hp, hpt, q, hne, hq⟩ ⟨hm, rfl, (2 : ℚ)^n, by positivity, hn⟩

end Q478.Twelve

