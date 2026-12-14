import Q474.Counter.OrbitSections
import Q474.Counter.TimeRadical

/-! Convert the projective graph estimate on an orbit into actual isolated
primes in its field of definition. The set of bad primes is uniform in m. -/

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith
open scoped NumberField Classical

namespace Q474.Counter
variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Fintype α] {W : Scheme.{0}} {n : ℕ}

set_option maxHeartbeats 750000 in
theorem orbit_places (e : K →+* L) (f : Option α → W.Rawˣ)
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (S : Fin n → Finset (Option α → ℤ)) (hS : ∀ i, (S i).Nonempty)
    (c : Fin n → (Option α → ℤ) → K) :
    ∃ T₀ : Finset (FinPlace L), ∀ T : Finset (FinPlace L), T₀ ⊆ T →
      ∀ (m : ℕ), 0 < m → ∀ x : W.pt K, x.eval (f none).val = m →
      (∀ i, x.eval (f (some i)).val = g i ^ m) →
      ∀ (z : Fin n → L) (hz : ∀ i, z i ≠ 0),
      (∀ i, z i = ∑ u : ↥(S i), e (c i u.val) * e (x.eval (Geometry.sectionCharacter f u.val).val)) →
      ∀ loss : ℝ, (∑ i, projectiveHeight
        (fun u : ↥(S i) => x.eval (Geometry.sectionCharacter f u.val).val)) ≤
        radical (radicalPlaces T m z hz) z + loss →
      ∀ i : Fin n, 2 * (loss + ∑ r, localCost (coeffError (fun u : ↥(S r) => e (c r u.val)))) +
        (∑ u : ↥(S i), ((u.val none).natAbs : ℝ)) * Real.log m <
          (m : ℝ) * projectiveHeight (fun u : ↥(S i) => ∏ j, g j ^ u.val (some j)) →
      ∃ v : FinPlace L, v ∉ T ∧ v.valuation L (m : L) = 1 ∧
        (placeOrder v L).ord (z i) = 1 ∧ ∀ r, r ≠ i → (placeOrder v L).ord (z r) = 0 := by
  letI : ∀ i, Nonempty ↥(S i) := fun i => by
    obtain ⟨u,hu⟩ := hS i
    exact ⟨⟨u,hu⟩⟩
  obtain ⟨T₀,hT₀⟩ := time_good_places (σ := fun i => ↥(S i))
    (fun _ u => e (∏ j, g j ^ u.val (some j))) (fun i u => e (c i u.val)) (by
      intro i u
      exact (map_ne_zero_iff _ e.injective).mpr
        (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hg j)))
  refine ⟨T₀, ?_⟩
  intro T hT m hm x ht hx z hz he loss h i hgap
  refine time_isolation (σ := fun i => ↥(S i)) T m hm
    (fun _ u => u.val none) (fun _ u => e (∏ j, g j ^ u.val (some j)))
    (fun r u => e (c r u.val)) (fun _ u => e (x.eval (Geometry.sectionCharacter f u.val).val))
    (fun _ u => mapped_orbit_monomial e f g m hm x ht hx u.val)
    (fun v hv => hT₀ v (fun hv₀ => hv (hT hv₀))) z hz he loss ?_ i ?_
  · simpa only [projectiveHeight_map] using h
  · simpa only [projectiveHeight_map] using hgap

end Q474.Counter
