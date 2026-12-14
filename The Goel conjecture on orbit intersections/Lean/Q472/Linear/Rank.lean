import Mathlib

/-!
Section 3, equation (3). Work in the multiplicative group of nonzero
elements, or its product over all pairs. Injectivity of integer powers
of one left coordinate implies injectivity for the product.

This file proves the shape of the solution set. Computing a base point
and generators from algebraic inputs uses the relation lattice in §3.
-/

namespace Q472.Linear.Rank

variable {G : Type*} [CommGroup G] {a b c : G} {n₀ m₀ : ℤ}

theorem translate_iff (h₀ : a ^ n₀ = b ^ m₀ * c) (n m : ℤ) :
    a ^ n = b ^ m * c ↔ a ^ (n - n₀) = b ^ (m - m₀) := by
  rw [zpow_sub, zpow_sub, h₀, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_eq_iff_eq_mul, ← mul_assoc, div_mul_cancel]

theorem determinant_eq {n₁ m₁ n₂ m₂ : ℤ}
    (ha : Function.Injective (fun k : ℤ => a ^ k))
    (h₀ : a ^ n₀ = b ^ m₀ * c)
    (h₁ : a ^ n₁ = b ^ m₁ * c)
    (h₂ : a ^ n₂ = b ^ m₂ * c) :
    (n₁ - n₀) * (m₂ - m₀) = (n₂ - n₀) * (m₁ - m₀) := by
  apply ha
  change a ^ ((n₁ - n₀) * (m₂ - m₀)) = a ^ ((n₂ - n₀) * (m₁ - m₀))
  rw [zpow_mul, zpow_mul, (translate_iff h₀ _ _).mp h₁,
    (translate_iff h₀ _ _).mp h₂, ← zpow_mul, ← zpow_mul,
    mul_comm (m₁ - m₀) (m₂ - m₀)]

private theorem multiples {u v : ℤ} (h : a ^ u = b ^ v) (k : ℤ) :
    a ^ (u * k) = b ^ (v * k) := by
  rw [zpow_mul, zpow_mul, h]

private theorem homogeneous_parameters (b : G)
    (ha : Function.Injective (fun k : ℤ => a ^ k)) :
    ∃ u v : ℤ, 0 ≤ v ∧ ∀ n m : ℤ,
      a ^ n = b ^ m ↔ ∃ k : ℤ, n = u * k ∧ m = v * k := by
  classical
  by_cases hex : ∃ d : ℕ, 0 < (d : ℤ) ∧ ∃ u : ℤ, a ^ u = b ^ (d : ℤ)
  · obtain ⟨hv, u, hu⟩ := Nat.find_spec hex
    refine ⟨u, (Nat.find hex : ℤ), hv.le, ?_⟩
    intro n m
    constructor
    · intro h
      have hrem : a ^ (n - u * (m / (Nat.find hex : ℤ))) =
          b ^ (m % (Nat.find hex : ℤ)) := by
        rw [Int.emod_def, zpow_sub, zpow_sub, h, multiples hu]
      have hnonneg := Int.emod_nonneg m (ne_of_gt hv)
      have hlt := Int.emod_lt_of_pos m hv
      have hzero : m % (Nat.find hex : ℤ) = 0 := by
        by_contra hne
        have hcast : ((m % (Nat.find hex : ℤ)).toNat : ℤ) =
            m % (Nat.find hex : ℤ) := Int.toNat_of_nonneg hnonneg
        have hmin : Nat.find hex ≤ (m % (Nat.find hex : ℤ)).toNat := by
          apply Nat.find_min' hex
          rw [hcast]
          exact ⟨lt_of_le_of_ne hnonneg (Ne.symm hne), _, hrem⟩
        omega
      have hm := sub_eq_zero.mp ((Int.emod_def m (Nat.find hex : ℤ)).symm.trans hzero)
      refine ⟨m / (Nat.find hex : ℤ), ha ?_, hm⟩
      exact h.trans ((congrArg (fun j : ℤ => b ^ j) hm).trans (multiples hu _).symm)
    · rintro ⟨k, rfl, rfl⟩
      exact multiples hu k
  · have nonpos (n m : ℤ) (h : a ^ n = b ^ m) : m ≤ 0 := by
      by_contra! hpos
      apply hex
      refine ⟨m.toNat, ?_⟩
      rw [Int.toNat_of_nonneg hpos.le]
      exact ⟨hpos, n, h⟩
    refine ⟨0, 0, le_rfl, ?_⟩
    intro n m
    constructor
    · intro h
      have hm : m = 0 := by
        have := nonpos n m h
        have hneg := nonpos (-n) (-m) (by rw [zpow_neg, zpow_neg, h])
        omega
      have hn : n = 0 := ha (by change a ^ n = a ^ (0 : ℤ); rw [h, hm, zpow_zero, zpow_zero])
      exact ⟨0, by simp [hn], by simp [hm]⟩
    · rintro ⟨k, rfl, rfl⟩
      simp

/-- With any solution as origin, one integral direction suffices.
The singleton case allows the zero direction. -/
theorem affine_parameters
    (ha : Function.Injective (fun k : ℤ => a ^ k))
    (h₀ : a ^ n₀ = b ^ m₀ * c) :
    ∃ u v : ℤ, 0 ≤ v ∧ ∀ n m : ℤ,
      a ^ n = b ^ m * c ↔ ∃ k : ℤ, n = n₀ + u * k ∧ m = m₀ + v * k := by
  obtain ⟨u, v, hv, h⟩ := homogeneous_parameters b ha
  refine ⟨u, v, hv, ?_⟩
  intro n m
  rw [translate_iff h₀, h]
  constructor
  · rintro ⟨k, hn, hm⟩
    exact ⟨k, by omega, by omega⟩
  · rintro ⟨k, hn, hm⟩
    exact ⟨k, by omega, by omega⟩

end Q472.Linear.Rank
