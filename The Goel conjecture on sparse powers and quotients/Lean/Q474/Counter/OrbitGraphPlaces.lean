import Q474.Counter.OrbitCutoff

/-! Select the rational error parameter after the discrepancy coefficient
is fixed. The excluded places and the additive constant may depend on it. -/

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta
open scoped NumberField Classical

namespace Q474.Counter

theorem graph_rate (slope B : ℝ) (hs : 0 < slope) (hb : 0 ≤ B) (l : ℕ) :
    ∃ ε : ℚ, 0 < ε ∧ 2 * (((l : ℝ) + 1) * ε * B) < slope := by
  have hp : 0 < 2 * ((l : ℝ) + 1) * (B + 1) := by positivity
  obtain ⟨ε,he,h⟩ := exists_rat_btwn (div_pos hs hp)
  refine ⟨ε, by exact_mod_cast he, ?_⟩
  have h' := (lt_div_iff₀ hp).mp h
  have ht := mul_pos he (show 0 < (l : ℝ) + 1 by positivity)
  linarith only [h',ht]

variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Fintype α] {W : Scheme.{0}} {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem orbit_graph_places (e : K →+* L) (f : Option α → W.Rawˣ)
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ j, g j ^ a j) ^ m))
    (S : Fin n → Finset (Option α → ℤ)) (hS : ∀ i, (S i).Nonempty)
    (c : Fin n → (Option α → ℤ) → K) (l : ℕ)
    (i : Fin n) (hi : 1 < ((S i).image (fun w => w ∘ some)).card) :
    ∃ ε : ℚ, 0 < ε ∧
    ∃ T₀ : Finset (FinPlace L), ∀ T : Finset (FinPlace L), T₀ ⊆ T →
      ∀ C : ℤ, ∃ b d : ℕ, ∀ m : ℕ, cutoff b d < m →
      ∀ x : W.pt K, x.eval (f none).val = m →
      (∀ j, x.eval (f (some j)).val = g j ^ m) →
      ∀ (z : Fin n → L) (hz : ∀ r, z r ≠ 0),
      (∀ r, z r = ∑ u : ↥(S r), e (c r u.val) * e (x.eval (Geometry.sectionCharacter f u.val).val)) →
      ∀ H : ℝ, H ≤ Real.log m + (m : ℝ) * ∑ j, height (g j) →
      (∑ r, projectiveHeight (fun u : ↥(S r) => x.eval (Geometry.sectionCharacter f u.val).val)) ≤
        radical (radicalPlaces T m z hz) z +
          (((l : ℝ) + 1) * (Real.log m + (∑ v ∈ T, primeWeight v) +
            (normalizedLogDiscriminant L + (ε : ℝ) * H)) + C) →
      ∃ v : FinPlace L, v ∉ T ∧ v.valuation L (m : L) = 1 ∧
        (placeOrder v L).ord (z i) = 1 ∧ ∀ r, r ≠ i → (placeOrder v L).ord (z r) = 0 := by
  obtain ⟨ε,he,hr⟩ := graph_rate _ (∑ j, height (g j))
    (projected_height_pos g hg hind (S i) hi)
    (Finset.sum_nonneg fun _ _ => height_nonneg _) l
  obtain ⟨T₀,hT₀⟩ := orbit_places_after e f g hg S hS c
  refine ⟨ε,he,T₀,?_⟩
  intro T hT C
  obtain ⟨b,d,h⟩ := hT₀ T hT i _ (((l : ℝ) + 1) * (1 + ε))
    (((l : ℝ) + 1) * ((∑ v ∈ T, primeWeight v) + normalizedLogDiscriminant L) + C) hr
  refine ⟨b,d,?_⟩
  intro m hm x ht hx z hz hev H hH hgraph
  apply h m hm x ht hx z hz hev
  have hmul := mul_le_mul_of_nonneg_left hH
    (show 0 ≤ ((l : ℝ) + 1) * (ε : ℝ) by positivity)
  linarith only [hgraph,hmul]

end Q474.Counter
