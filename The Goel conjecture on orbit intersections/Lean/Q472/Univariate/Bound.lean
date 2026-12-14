import Q472.Height.NumberField
import Q472.Height.Cutoff
import Q472.Pairing.Minimal

/-!
Section 6. On a progression where distinct bases have non-torsion quotients,
a nonempty one-variable exponential polynomial has a finite zero search once
the coefficient root bound, the slope certificate, and the height estimate
for minimal vanishing subsums are supplied.
-/

namespace Q472.Univariate.Bound

open Q472.Height.NumberField

variable {K : Type*} [Field K] [_root_.NumberField K]

/-- The search includes the coefficient exceptions and the logarithmic cutoff. -/
def cutoff (E L C : ℕ) : ℕ := max E ((4 * (L * C)) ^ 2)

/-- The height input is needed only beyond the coefficient exceptions and
only for distinct bases in the same minimal vanishing subsum. -/
def MinimalHeightBound (s : Finset Kˣ) (p : Kˣ → Polynomial K) (E C : ℕ) : Prop :=
  ∀ n : ℕ, E < n → ∀ t : Finset Kˣ, t ⊆ s →
    (∑ u ∈ t, (p u).eval (n : K) * (u : K) ^ n) = 0 →
    (∀ v : Finset Kˣ, v ⊆ t → v.Nonempty →
      (∑ u ∈ v, (p u).eval (n : K) * (u : K) ^ n) = 0 → v = t) →
    ∀ a ∈ t, ∀ b ∈ t, a ≠ b →
      height ((a / b) ^ n) ≤ (C : ℝ) * (1 + Real.log ((n : ℝ) + 2))

/-- A positive certified lower bound for the heights of all distinct
quotients excludes torsion. The sum itself may have proper zero subsums. -/
theorem zero_le {s : Finset Kˣ} {p : Kˣ → Polynomial K} {E L C : ℕ}
    (hs : s.Nonempty)
    (hslope : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 1 ≤ (L : ℝ) * height (a / b))
    (hcoeff : ∀ u ∈ s, ∀ n : ℕ, (p u).eval (n : K) = 0 → n ≤ E)
    (hblock : MinimalHeightBound s p E C)
    (n : ℕ) (hz : (∑ u ∈ s, (p u).eval (n : K) * (u : K) ^ n) = 0) :
    n ≤ cutoff E L C := by
  classical
  unfold cutoff
  rcases le_or_gt n E with hn | hn
  · exact hn.trans (le_max_left _ _)
  obtain ⟨a, ha⟩ := hs
  obtain ⟨t, hts, hat, htzero, htmin⟩ :=
    Q472.Pairing.Minimal.exists_block
      (fun u : Kˣ => (p u).eval (n : K) * (u : K) ^ n) s hz a ha
  have hpair : ∃ b ∈ t, a ≠ b := by
    by_contra! hall
    have hsingleton : t = {a} := by
      ext b
      rw [Finset.mem_singleton]
      constructor
      · intro hb
        exact (hall b hb).symm
      · rintro rfl
        exact hat
    rw [hsingleton, Finset.sum_singleton] at htzero
    have hne : (p a).eval (n : K) ≠ 0 := fun h => (not_le.mpr hn) (hcoeff a ha n h)
    exact (mul_ne_zero hne (pow_ne_zero n a.ne_zero)) htzero
  obtain ⟨b, hbt, hab⟩ := hpair
  have hupper := hblock n hn t hts htzero htmin a hat b hbt hab
  have hlower := hslope a ha b (hts hbt) hab
  refine le_trans ?_ (le_max_right E ((4 * (L * C)) ^ 2))
  apply Q472.Height.Cutoff.log_cutoff
  calc
    (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
    _ ≤ (n : ℝ) * ((L : ℝ) * height (a / b)) :=
      mul_le_mul_of_nonneg_left hlower (Nat.cast_nonneg n)
    _ = (L : ℝ) * height ((a / b) ^ n) := by rw [height_pow]; ring
    _ ≤ (L : ℝ) * ((C : ℝ) * (1 + Real.log ((n : ℝ) + 2))) :=
      mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg L)
    _ = ((L * C : ℕ) : ℝ) * (1 + Real.log ((n : ℝ) + 2)) := by
      rw [Nat.cast_mul, mul_assoc]

end Q472.Univariate.Bound
