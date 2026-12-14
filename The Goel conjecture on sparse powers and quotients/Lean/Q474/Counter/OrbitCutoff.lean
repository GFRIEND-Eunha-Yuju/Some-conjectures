import Q474.Counter.OrbitPlaces
import Q474.Counter.ProjectedGap

/-! Choose the bad places before the error constants. For a fixed projected
support the gap and the isolated prime then hold beyond one cutoff. -/

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith
open scoped NumberField Classical

namespace Q474.Counter
variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Fintype α] {W : Scheme.{0}} {n : ℕ}

theorem projected_gap_cutoff (slope degree cost rate logCost fixedCost : ℝ)
    (hs : 2 * rate < slope) :
    ∃ b c : ℕ, ∀ m : ℕ, cutoff b c < m → ∀ loss : ℝ,
      loss ≤ rate * m + logCost * Real.log m + fixedCost →
      2 * (loss + cost) + degree * Real.log m < (m : ℝ) * slope := by
  have hp := sub_pos.mpr hs
  obtain ⟨b,hb⟩ := exists_nat_gt ((slope - 2 * rate)⁻¹ * (degree + 2 * logCost))
  obtain ⟨c,hc⟩ := exists_nat_gt ((slope - 2 * rate)⁻¹ * (2 * (fixedCost + cost)))
  refine ⟨b,c,fun m hm loss h =>
    projected_gap slope degree loss cost rate logCost fixedCost _ b c m hm
      (inv_pos.mpr hp) ?_ hb.le hc.le h⟩
  rw [inv_mul_cancel₀ hp.ne']

set_option maxHeartbeats 800000 in
theorem orbit_places_after (e : K →+* L) (f : Option α → W.Rawˣ)
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (S : Fin n → Finset (Option α → ℤ)) (hS : ∀ i, (S i).Nonempty)
    (c : Fin n → (Option α → ℤ) → K) :
    ∃ T₀ : Finset (FinPlace L), ∀ T : Finset (FinPlace L), T₀ ⊆ T →
      ∀ (i : Fin n) (rate logCost fixedCost : ℝ),
      2 * rate < projectiveHeight (fun u : ↥(S i) => ∏ j, g j ^ u.val (some j)) →
      ∃ b d : ℕ, ∀ m : ℕ, cutoff b d < m →
      ∀ x : W.pt K, x.eval (f none).val = m →
      (∀ j, x.eval (f (some j)).val = g j ^ m) →
      ∀ (z : Fin n → L) (hz : ∀ r, z r ≠ 0),
      (∀ r, z r = ∑ u : ↥(S r), e (c r u.val) * e (x.eval (Geometry.sectionCharacter f u.val).val)) →
      (∑ r, projectiveHeight (fun u : ↥(S r) => x.eval (Geometry.sectionCharacter f u.val).val)) ≤
        radical (radicalPlaces T m z hz) z + (rate * m + logCost * Real.log m + fixedCost) →
      ∃ v : FinPlace L, v ∉ T ∧ v.valuation L (m : L) = 1 ∧
        (placeOrder v L).ord (z i) = 1 ∧ ∀ r, r ≠ i → (placeOrder v L).ord (z r) = 0 := by
  obtain ⟨T₀,hT₀⟩ := orbit_places e f g hg S hS c
  refine ⟨T₀,?_⟩
  intro T hT i rate logCost fixedCost hs
  obtain ⟨b,d,hgap⟩ := projected_gap_cutoff _ (∑ u : ↥(S i), ((u.val none).natAbs : ℝ))
    (∑ r, localCost (coeffError (fun u : ↥(S r) => e (c r u.val)))) rate logCost fixedCost hs
  refine ⟨b,d,?_⟩
  intro m hm x ht hx z hz he h
  exact hT₀ T hT m (Nat.zero_lt_of_lt hm) x ht hx z hz he _ h i (hgap m hm _ le_rfl)

end Q474.Counter
