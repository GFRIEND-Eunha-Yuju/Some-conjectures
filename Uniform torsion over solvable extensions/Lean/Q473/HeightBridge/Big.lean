import Mathlib

/-!
# A nonzero twisted pluricanonical section and its chart coordinates

Write the positive dimension as n + 1. The lower growth estimate only
needs to hold for arbitrarily large exponents. The upper estimate on the
hyperplane can start at any prescribed exponent.
-/

namespace Q473.Height

theorem growth_dimension_gap (n : ℕ) (source target : ℕ → ℕ)
    {c C : ℝ} (hc : 0 < c)
    (big : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ c * (m : ℝ) ^ (n + 1) ≤ source m)
    (hyperplane : ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (target m : ℝ) ≤ C * (m : ℝ) ^ n) :
    ∃ m : ℕ, 0 < m ∧ target m < source m := by
  obtain ⟨start, upper⟩ := hyperplane
  obtain ⟨threshold, hthreshold⟩ := exists_nat_gt (C / c)
  obtain ⟨m, hm, lower⟩ := big (max start (threshold + 1))
  have hstart : start ≤ m := (le_max_left _ _).trans hm
  have ht : threshold + 1 ≤ m := (le_max_right _ _).trans hm
  have hmpos : 0 < m := lt_of_lt_of_le (Nat.succ_pos _) ht
  have hreal : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hthreshold' : (threshold : ℝ) ≤ m := by
    exact_mod_cast (Nat.le_of_succ_le ht)
  have hcoeff : C < (m : ℝ) * c :=
    (div_lt_iff₀ hc).mp (lt_of_lt_of_le hthreshold hthreshold')
  have hgap : (target m : ℝ) < source m := by
    calc
      (target m : ℝ) ≤ C * (m : ℝ) ^ n := upper m hstart
      _ < ((m : ℝ) * c) * (m : ℝ) ^ n :=
        mul_lt_mul_of_pos_right hcoeff (pow_pos hreal n)
      _ = c * (m : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      _ ≤ (source m : ℝ) := lower
  exact ⟨m, hmpos, by exact_mod_cast hgap⟩

section Sections

variable {k : Type*} [Field k]

theorem nonzero_restriction_kernel {V W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (restriction : V →ₗ[k] W) (gap : Module.finrank k W < Module.finrank k V) :
    ∃ s : V, s ≠ 0 ∧ restriction s = 0 := by
  by_contra h
  have hi : Function.Injective restriction := by
    intro x y hxy
    by_contra hne
    exact h ⟨x - y, sub_ne_zero.mpr hne, by rw [map_sub, hxy, sub_self]⟩
  exact (not_le_of_gt gap) (LinearMap.finrank_le_finrank_of_injective hi)

/-- V, W and T represent sections of mK, its restriction to H, and mK-H.
Only exactness in the middle is needed for the lift. -/
theorem twisted_section_of_growth
    (V W T : ℕ → Type*)
    [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)] [∀ m, FiniteDimensional k (V m)]
    [∀ m, AddCommGroup (W m)] [∀ m, Module k (W m)] [∀ m, FiniteDimensional k (W m)]
    [∀ m, AddCommGroup (T m)] [∀ m, Module k (T m)]
    (incl : ∀ m, T m →ₗ[k] V m) (restriction : ∀ m, V m →ₗ[k] W m)
    (hexact : ∀ m, LinearMap.range (incl m) = LinearMap.ker (restriction m))
    (n : ℕ) {c C : ℝ} (hc : 0 < c)
    (big : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      c * (m : ℝ) ^ (n + 1) ≤ Module.finrank k (V m))
    (hyperplane : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (Module.finrank k (W m) : ℝ) ≤ C * (m : ℝ) ^ n) :
    ∃ m : ℕ, 0 < m ∧ ∃ t : T m, t ≠ 0 ∧ incl m t ≠ 0 ∧ restriction m (incl m t) = 0 := by
  obtain ⟨m, hm, gap⟩ := growth_dimension_gap n (fun m => Module.finrank k (V m))
    (fun m => Module.finrank k (W m)) hc big hyperplane
  obtain ⟨s, hs, hker⟩ := nonzero_restriction_kernel (restriction m) gap
  have hrange : s ∈ LinearMap.range (incl m) := by
    rw [hexact m]
    exact LinearMap.mem_ker.mpr hker
  obtain ⟨t, ht⟩ := hrange
  refine ⟨m, hm, t, ?_, ?_, ?_⟩
  · intro hz
    exact hs (ht.symm.trans (by rw [hz, map_zero]))
  · rw [ht]
    exact hs
  · rw [ht]
    exact hker

end Sections

/-- At the generic point the map multiplying by the twisted section,
after division by the chosen power of beta, is linear on a line.
Its value at 1 is the common projective scale. -/
theorem pluricanonical_coordinates {F D A : Type*} [Field F]
    (multiply : F →ₗ[F] F) (hne : Function.Injective multiply)
    (x : D → F) (jac : A → F) (m : ℕ) (hj : ∀ a, jac a ≠ 0)
    (localCoeff : A → D → F)
    (transition : ∀ a j, localCoeff a j * jac a ^ m = multiply (x j)) :
    ∃ c : F, c ≠ 0 ∧ (∀ j, multiply (x j) = c * x j) ∧
      (∀ a j, multiply (x j) / jac a ^ m = localCoeff a j) ∧
      ∀ a j, localCoeff a j = (c / jac a ^ m) * x j := by
  have scale (j : D) : multiply (x j) = multiply 1 * x j := by
    have h := multiply.map_smul (x j) (1 : F)
    simp only [smul_eq_mul, mul_one] at h
    exact h.trans (mul_comm _ _)
  have chart (a : A) (j : D) : multiply (x j) / jac a ^ m = localCoeff a j :=
    (div_eq_iff (pow_ne_zero m (hj a))).mpr (transition a j).symm
  refine ⟨multiply 1, ?_, scale, chart, ?_⟩
  · intro h
    exact one_ne_zero (hne (h.trans (map_zero multiply).symm))
  · intro a j
    rw [← chart a j, scale j, div_eq_mul_inv, div_eq_mul_inv]
    ring

end Q473.Height
