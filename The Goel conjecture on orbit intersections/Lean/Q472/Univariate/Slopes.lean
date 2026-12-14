import Q472.Height.NumberField

/-!
Section 6. A finite table of rational lower bounds gives the integer
multiplier used in Univariate.Bound.zero_le. Computing the rational
certificates is separate from taking the maximum of their denominators.
-/

namespace Q472.Univariate.Slopes

open Q472.Height.NumberField

/-- Entries for torsion quotients can be filled with any rational number. -/
def multiplier {α : Type*} (t : Finset α) (q : α → α → ℚ) : ℕ :=
  t.sup fun u => t.sup fun v => (q u v).den

theorem one_le_den_mul {q : ℚ} {h : ℝ} (hq : 0 < q) (hlt : (q : ℝ) < h) :
    1 ≤ (q.den : ℝ) * h := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast Nat.pos_of_ne_zero q.den_ne_zero
  have heq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def, mul_comm, div_mul_cancel₀ _ hd.ne']
  have hp : (0 : ℝ) < q.num := by
    rw [← heq]
    exact mul_pos hd (by exact_mod_cast hq)
  have hnum : (0 : ℤ) < q.num := by exact_mod_cast hp
  have hone : (1 : ℤ) ≤ q.num := by omega
  calc
    (1 : ℝ) ≤ (q.num : ℝ) := by exact_mod_cast hone
    _ = (q.den : ℝ) * (q : ℝ) := heq.symm
    _ ≤ (q.den : ℝ) * h := mul_le_mul_of_nonneg_left hlt.le hd.le

variable {K : Type*} [Field K] [_root_.NumberField K]

theorem multiplier_spec (t : Finset Kˣ) (q : Kˣ → Kˣ → ℚ)
    (hq : ∀ u ∈ t, ∀ v ∈ t, ¬ IsOfFinOrder (u / v) →
      0 < q u v ∧ (q u v : ℝ) < height (u / v)) :
    ∀ u ∈ t, ∀ v ∈ t, ¬ IsOfFinOrder (u / v) →
      1 ≤ (multiplier t q : ℝ) * height (u / v) := by
  intro u hu v hv hnt
  obtain ⟨hpos, hlt⟩ := hq u hu v hv hnt
  have hd : (q u v).den ≤ multiplier t q := by
    unfold multiplier
    exact (Finset.le_sup (f := fun b => (q u b).den) hv).trans
      (Finset.le_sup (f := fun a => t.sup fun b => (q a b).den) hu)
  exact (one_le_den_mul hpos hlt).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd)
      (height_pos_of_not_isOfFinOrder _ hnt).le)

theorem exists_multiplier (t : Finset Kˣ) :
    ∃ L : ℕ, ∀ u ∈ t, ∀ v ∈ t, ¬ IsOfFinOrder (u / v) →
      1 ≤ (L : ℝ) * height (u / v) := by
  have cert : ∀ u v : Kˣ, ∃ q : ℚ, ¬ IsOfFinOrder (u / v) →
      0 < q ∧ (q : ℝ) < height (u / v) := by
    intro u v
    by_cases h : IsOfFinOrder (u / v)
    · exact ⟨1, fun hnt => (hnt h).elim⟩
    obtain ⟨q, hp, hlt, _⟩ := positive_rational_slope (u / v) h
    exact ⟨q, fun _ => ⟨hp, hlt⟩⟩
  choose q hq using cert
  exact ⟨multiplier t q, multiplier_spec t q (fun u _ v _ => hq u v)⟩

/-- The slope hypothesis of Univariate.Bound.zero_le after regrouping. -/
theorem exists_multiplier_of_nondegenerate (t : Finset Kˣ)
    (hnt : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → ¬ IsOfFinOrder (u / v)) :
    ∃ L : ℕ, ∀ u ∈ t, ∀ v ∈ t, u ≠ v → 1 ≤ (L : ℝ) * height (u / v) := by
  obtain ⟨L, hL⟩ := exists_multiplier t
  exact ⟨L, fun u hu v hv huv => hL u hu v hv (hnt u hu v hv huv)⟩

end Q472.Univariate.Slopes
