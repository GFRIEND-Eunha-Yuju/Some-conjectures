import Q474.Counter.ContactCount

/-! The two contact counts in the common-model inequality of TotalBound. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Solvers
open scoped NumberField Classical

namespace Q474.Counter
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    {X : Scheme.{0}} {π : X ⟶ Sp k} {A D : Set X} {n : ℕ}

theorem weighted_contacts (first : Contact π A) (second : Contact π D) (x : X.pt K)
    (l : ℕ) (T : Finset (FinPlace K)) (m : ℕ) (hm : 0 < m)
    (z : Fin n → K) (hz : ∀ i, z i ≠ 0)
    (hp : ∀ v : FinPlace K, v ∉ T → v.valuation K (m : K) = 1 → ¬ first.hit x v)
    (hq : ∀ v : FinPlace K, v ∉ T → v.valuation K (m : K) = 1 →
      second.hit x v → v.valuation K (∏ i, z i) < 1) :
    (l : ℝ) * first.count x + second.count x ≤
      radical (radicalPlaces T m z hz) z +
        ((l : ℝ) + 1) * (Real.log m + ∑ v ∈ T, primeWeight v) := by
  have h₁ := mul_le_mul_of_nonneg_left (boundary_count first x T m hm hp)
    (Nat.cast_nonneg (α := ℝ) l)
  have h₂ := divisor_count second x T m hm z hz hq
  linarith only [h₁, h₂]

theorem total_of_reductions (first : Contact π A) (second : Contact π D) (x : X.pt K)
    (l : ℕ) (T : Finset (FinPlace K)) (m : ℕ) (hm : 0 < m)
    (z : Fin n → K) (hz : ∀ i, z i ≠ 0)
    (hp : ∀ v : FinPlace K, v ∉ T → v.valuation K (m : K) = 1 → ¬ first.hit x v)
    (hq : ∀ v : FinPlace K, v ∉ T → v.valuation K (m : K) = 1 →
      second.hit x v → v.valuation K (∏ i, z i) < 1)
    {height correction cost : ℝ}
    (h : height ≤ (l : ℝ) * first.count x + second.count x +
      ((l : ℝ) + 1) * correction + cost) :
    height ≤ radical (radicalPlaces T m z hz) z +
      (((l : ℝ) + 1) * (Real.log m + (∑ v ∈ T, primeWeight v) + correction) + cost) := by
  linarith only [h, weighted_contacts first second x l T m hm z hz hp hq]

theorem total_of_excluded (first : Contact π A) (second : Contact π D) (x : X.pt K)
    (l : ℕ) (T : Finset (FinPlace K)) (m : ℕ) (hm : 0 < m)
    (z : Fin n → K) (hz : ∀ i, z i ≠ 0)
    (hex : ∀ v ∈ T, ¬ first.hit x v ∧ ¬ second.hit x v)
    (hp : ∀ v : FinPlace K, v ∉ T → v.valuation K (m : K) = 1 → ¬ first.hit x v)
    (hq : ∀ v : FinPlace K, v ∉ T → v.valuation K (m : K) = 1 →
      second.hit x v → v.valuation K (∏ i, z i) < 1)
    {height correction cost : ℝ}
    (h : height ≤ (l : ℝ) * first.count x + second.count x +
      ((l : ℝ) + 1) * correction + cost) :
    height ≤ radical (radicalPlaces T m z hz) z +
      (((l : ℝ) + 1) * (Real.log m + correction) + cost) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (boundary_count_excluded first x T m hm (fun v hv => (hex v hv).1) hp)
    (Nat.cast_nonneg (α := ℝ) l)
  have h₂ := divisor_count_excluded second x T m hm z hz (fun v hv => (hex v hv).2) hq
  linarith only [h, h₁, h₂]

end Q474.Counter
