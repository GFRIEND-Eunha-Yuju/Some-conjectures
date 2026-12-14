import Q474.Arithmetic.SupportTests
import Q474.Arithmetic.SClassification
import Q474.Counter.ContactCount

/-! The radical estimate applied to the quotient itself, with all distinct
factors counted once and their multiplicities restored in the local bound. -/
open OAI.NumberTheory.Transcendence.Arith Finset
namespace Q474.Arithmetic
open scoped Classical
variable {K Γ : Type} [Field K] [NumberField K] [CommGroup Γ]

theorem expanding_product_cut (χ : Γ →* K) (S : Set (FinPlace K))
    {n : ℕ} (P : Fin n → MonoidAlgebra (Polynomial K) Γ) (e : Fin n → ℕ)
    (D : ℕ) (hD : ∀ i, e i ≤ D)
    (γ : Γ) (hγ : γ ∈ (∏ i, P i ^ e i).coeff.support)
    (w : FinPlace K) (hw : w ∉ S)
    (T : Finset (FinPlace K)) (hwT : w ∈ T)
    (hc : ∀ v : FinPlace K, v ∉ T → ∀ i m j, v.abv (supportValues (P i) m j) ≤ 1)
    (hu : ∀ v : FinPlace K, v ∉ T → ∀ i, ∀ a ∈ (P i).coeff.support, v.abv (χ a) = 1)
    (N b c : ℕ) (linear logCost fixedCost scale : ℝ)
    (hscale : 0 < scale)
    (hslope : 1 ≤ scale * ((Place.fin w).weight * Real.log (w.abv (χ γ)) - linear))
    (hb : scale * logCost ≤ b) (hf : scale * fixedCost ≤ c)
    (loss : ℕ → ℝ)
    (hz : ∀ m ≥ N, ∀ i, recurrenceEval χ m (P i) ≠ 0)
    (hg : ∀ m, ∀ hm : N ≤ m, ∑ i, absoluteHeight (supportPowers χ (P i) m) ≤
      radical (Counter.radicalPlaces T m (fun i => recurrenceEval χ m (P i)) (hz m hm))
        (fun i => recurrenceEval χ m (P i)) + loss m)
    (hcost : ∀ m ≥ N,
      (D : ℝ) * (loss m + ∑ i, localCost (coeffError (supportValues (P i) m))) ≤
        linear * m + logCost * Real.log m + fixedCost)
    (m : ℕ) (hint : recurrenceEval χ m (∏ i, P i ^ e i) ∈ S.integer K) :
    m < max N (cutoff b c + 1) := by
  refine expanding_cutoff χ S _ γ w hw N b c linear logCost fixedCost scale
    hscale hslope hb hf ?_ m hint
  intro k hk
  let V := Counter.radicalPlaces T k (fun i => recurrenceEval χ k (P i)) (hz k hk)
  have ht (v : FinPlace K) (hv : v ∈ V) : v ∉ T :=
    ((Counter.mem_radicalPlaces T k _ (hz k hk) v).mp hv).1
  exact (product_estimate χ P e D hD γ hγ k V w (fun h => ht w h hwT) (loss k)
    (hz k hk) (fun v hv i j => hc v (ht v hv) i k j)
    (fun v hv i => supportPowers_max χ (P i) k (hz k hk i) v (hu v (ht v hv) i))
    (hg k hk)).trans (hcost k hk)

theorem exists_test_set (χ : Γ →* K) {n : ℕ}
    (P : Fin n → MonoidAlgebra (Polynomial K) Γ) (U : Finset (FinPlace K)) :
    ∃ T : Finset (FinPlace K), U ⊆ T ∧
      (∀ v : FinPlace K, v ∉ T → ∀ i m j, v.abv (supportValues (P i) m j) ≤ 1) ∧
      ∀ v : FinPlace K, v ∉ T → ∀ i, ∀ a ∈ (P i).coeff.support, v.abv (χ a) = 1 := by
  obtain ⟨D, hD, h⟩ := root_tests χ P
  have hn : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  let T := U ∪ (Counter.finite_nonunits hn).toFinset
  have he (v : FinPlace K) (hv : v ∉ T) : v.valuation K (D : K) = 1 := by
    by_contra hm
    exact hv (mem_union_right _ ((Counter.finite_nonunits hn).mem_toFinset.mpr hm))
  exact ⟨T, subset_union_left, fun v hv => (h v (he v hv)).1, fun v hv => (h v (he v hv)).2⟩

end Q474.Arithmetic
