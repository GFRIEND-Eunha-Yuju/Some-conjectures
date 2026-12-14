import Q473.HeightBridge.PolyBounds
import Q473.HeightBridge.NormalizeCoords

/-!
# A common bound for homogeneous fractions on normalized charts

The common numerator bound is multiplied by the denominator allowance
to the largest exponent. The supremum of an empty family of exponents
is zero. The denominator is nonzero even when there are no numerators.
-/

open Filter

namespace Q473.Height

theorem fraction_budget {k V D A T : Type*} [Field k] [Finite A] [Finite T]
    (v : V → AbsoluteValue k ℝ)
    (hv : ∀ᶠ u in cofinite, ∀ y z : k, v u (y + z) ≤ max (v u y) (v u z))
    (hu : ∀ z : k, z ≠ 0 → ∀ᶠ u in cofinite, v u z = 1)
    (Q : A → MvPolynomial D k) (d : A → ℕ) (hq : ∀ a, (Q a).IsHomogeneous (d a))
    (C : V → ℝ) (hc : ∀ u, 1 ≤ C u) (hco : ∀ᶠ u in cofinite, C u = 1)
    (N : A → T → MvPolynomial D k) (r : A → T → ℕ)
    (hn : ∀ a t, (N a t).IsHomogeneous (d a * r a t)) :
    ∃ B : V → ℝ, (∀ u, 1 ≤ B u) ∧ (∀ᶠ u in cofinite, B u = 1) ∧
      ∀ u (x : D → k) (c : k), c ≠ 0 → (∀ j, v u ((c • x) j) ≤ 1) →
        ∀ a, 1 ≤ C u * v u (MvPolynomial.eval (c • x) (Q a)) →
          MvPolynomial.eval x (Q a) ≠ 0 ∧
          ∀ t, v u (MvPolynomial.eval x (N a t) / MvPolynomial.eval x (Q a) ^ r a t) ≤ B u := by
  classical
  let _ := Fintype.ofFinite (A × T)
  let R := Finset.univ.sup (fun i : A × T => r i.1 i.2)
  obtain ⟨b, hb, hbo, bound⟩ :=
    poly_family_budget v hv hu (fun i : A × T => N i.1 i.2)
  refine ⟨fun u => b u * C u ^ R, fun u => one_le_mul_of_one_le_of_one_le
    (hb u) (one_le_pow₀ (hc u)), ?_, ?_⟩
  · filter_upwards [hbo, hco] with u hu' hc'
    simp only [hu', hc', one_pow, one_mul]
  intro u x c hcx hnorm a ha
  have hq' : MvPolynomial.eval (c • x) (Q a) ≠ 0 := by
    intro hz
    rw [hz, map_zero, mul_zero] at ha
    exact (not_le_of_gt zero_lt_one) ha
  refine ⟨(rescaled_fraction x (P := Q a) (r := 1)
    (by simpa only [mul_one] using hq a) (hq a) hcx hq').1, ?_⟩
  intro t
  have hr : r a t ≤ R :=
    Finset.le_sup (f := fun i : A × T => r i.1 i.2) (Finset.mem_univ (a, t))
  have hp := (v u).pos_iff.mpr hq'
  have hb' := zero_le_one.trans (hb u)
  rw [(rescaled_fraction x (hn a t) (hq a) hcx hq').2, map_div₀, map_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hc u) hr) hb')
  apply (div_le_iff₀ (pow_pos hp _)).mpr
  rw [mul_assoc, ← mul_pow]
  exact (bound u (a, t) (c • x) hnorm).trans
    (le_mul_of_one_le_right hb' (one_le_pow₀ ha))

end Q473.Height
