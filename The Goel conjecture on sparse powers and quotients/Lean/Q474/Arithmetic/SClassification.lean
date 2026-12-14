import Q474.Arithmetic.SResidue
import Q474.Arithmetic.BaseFieldCounts
import Q474.Threshold
import Q474.ActualCounts

/-! Classify the quotient using the given set S throughout. -/
namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Arith IsDedekindDomain NumberField Q474.Decision
variable {K Γ : Type*} [Field K] [NumberField K] [CommGroup Γ]

def Hits (χ : Γ →* K) (S : Set (FinPlace K))
    (F G : MonoidAlgebra (Polynomial K) Γ) (m : ℕ) : Prop :=
  recurrenceEval χ m G ≠ 0 ∧
    recurrenceEval χ m F / recurrenceEval χ m G ∈ S.integer K

theorem hits_divided (χ : Γ →* K) (S : Set (FinPlace K))
    {F G H : MonoidAlgebra (Polynomial K) Γ} (he : F = G * H) (m : ℕ) :
    Hits χ S F G m ↔ recurrenceEval χ m G ≠ 0 ∧ recurrenceEval χ m H ∈ S.integer K := by
  unfold Hits
  refine and_congr_right fun hg => ?_
  rw [he, map_mul, mul_comm, mul_div_cancel_right₀ _ hg]

theorem integral_quotient_table (χ : Γ →* K) (S : Set (FinPlace K)) (hS : S.Finite)
    {F G H : MonoidAlgebra (Polynomial K) Γ} (he : F = G * H)
    (hb : ∀ i ∈ H.coeff.support, χ i ∈ S.integer K)
    (bound : ℕ) (hG : ∀ m, bound < m → recurrenceEval χ m G ≠ 0)
    (nonzero : ℕ → Bool) (ht : ∀ m, nonzero m = true ↔ recurrenceEval χ m G ≠ 0) :
    ∃ T : PeriodicTable, 0 < T.period ∧ ∀ m, T.accept m = true ↔ Hits χ S F G m := by
  classical
  obtain ⟨T, hT, hs⟩ := exists_original_S_table S hS
    (fun i : H.coeff.support =>
      coefficients (H.coeff i.val).coeff ((H.coeff i.val).natDegree + 1))
    (fun i => χ i.val) (fun i => hb _ i.property)
  refine ⟨T.removeZeros bound nonzero, hT, fun m => ?_⟩
  have hn (m : ℕ) (hm : bound < m) : nonzero m = true := (ht m).mpr (hG m hm)
  rw [PeriodicTable.removeZeros_accept T hT hn, Bool.and_eq_true, ht, hs,
    expSum_recurrenceEval, hits_divided χ S he, and_comm]

theorem hits_finite_table (hit : ℕ → Prop) (test : ℕ → Bool)
    (ht : ∀ m, test m = true ↔ hit m) (M : ℕ) (hm : ∀ m, hit m → m < M) :
    ∀ m, (PeriodicTable.finiteOnly M test).accept m = true ↔ hit m := by
  intro m
  rw [PeriodicTable.finiteOnly_accept, ht]
  exact ⟨And.right, fun h => ⟨hm m h, h⟩⟩

/-- The local slope is reduced by the linear error in the radical estimate.
The two integer costs are rounded upwards before the finite search. -/
theorem expanding_cutoff (χ : Γ →* K) (S : Set (FinPlace K))
    (H : MonoidAlgebra (Polynomial K) Γ) (γ : Γ) (v : FinPlace K) (hv : v ∉ S)
    (M b c : ℕ) (linear logCost fixedCost scale : ℝ)
    (hscale : 0 < scale)
    (hslope : 1 ≤ scale * ((Place.fin v).weight * Real.log (v.abv (χ γ)) - linear))
    (hb : scale * logCost ≤ b) (hc : scale * fixedCost ≤ c)
    (hmass : ∀ m ≥ M, (Place.fin v).weight *
      (Real.log (v.abv (χ γ)) * m - Real.log (v.abv (recurrenceEval χ m H))) ≤
      linear * m + logCost * Real.log m + fixedCost)
    (m : ℕ) (hint : recurrenceEval χ m H ∈ S.integer K) :
    m < max M (cutoff b c + 1) := by
  by_contra! h
  have h₁ := (le_max_left _ _).trans h
  have h₂ : cutoff b c < m := (le_max_right _ _).trans h
  have hh := scaled_cutoff b c m h₂ _ _ _ scale hscale hslope hb hc
  have hval : v.abv (recurrenceEval χ m H) ≤ 1 :=
    (v.abv_le_one_iff _).mpr (hint v hv)
  have hn := mul_nonpos_of_nonneg_of_nonpos (Place.fin v).weight_pos.le
    (Real.log_nonpos (v.abv.nonneg _) hval)
  linarith only [hh, hmass m h₁, hn]

theorem hits_table (χ : Γ →* K) (S : Set (FinPlace K)) (hS : S.Finite)
    (F G : MonoidAlgebra (Polynomial K) Γ)
    (M : ℕ) (hd : ¬ G ∣ F → ∀ m, Hits χ S F G m → m < M)
    (bound : ℕ) (hG : G ≠ 0 → ∀ m, bound < m → recurrenceEval χ m G ≠ 0)
    (hbudget : G ≠ 0 → ∀ H, F = G * H → ∀ γ ∈ H.coeff.support, ∀ v : FinPlace K, v ∉ S →
      1 < v.valuation K (χ γ) →
      ∃ (N b c : ℕ) (linear logCost fixedCost scale : ℝ), 0 < scale ∧
        1 ≤ scale * ((Place.fin v).weight * Real.log (v.abv (χ γ)) - linear) ∧
        scale * logCost ≤ b ∧ scale * fixedCost ≤ c ∧
        ∀ m ≥ N, (Place.fin v).weight *
          (Real.log (v.abv (χ γ)) * m - Real.log (v.abv (recurrenceEval χ m H))) ≤
          linear * m + logCost * Real.log m + fixedCost)
    (nonzero test : ℕ → Bool) (hn : ∀ m, nonzero m = true ↔ recurrenceEval χ m G ≠ 0)
    (ht : ∀ m, test m = true ↔ Hits χ S F G m) :
    ∃ T : PeriodicTable, 0 < T.period ∧ ∀ m, T.accept m = true ↔ Hits χ S F G m := by
  classical
  by_cases hg : G = 0
  · exact ⟨PeriodicTable.finiteOnly 0 test, Nat.zero_lt_one,
      hits_finite_table _ _ ht 0 fun m hm => (hm.1 (by rw [hg, map_zero])).elim⟩
  by_cases h : G ∣ F
  · obtain ⟨H, he⟩ := h
    by_cases hb : ∀ i ∈ H.coeff.support, χ i ∈ S.integer K
    · exact integral_quotient_table χ S hS he hb bound (hG hg) nonzero hn
    change ¬ ∀ i ∈ H.coeff.support, ∀ v : FinPlace K, v ∉ S → v.valuation K (χ i) ≤ 1 at hb
    push Not at hb
    obtain ⟨γ, hγ, v, hv, hval⟩ := hb
    obtain ⟨N, b, c, l, a, d, t, ht', hl, ha, hd', hmass⟩ := hbudget hg H he γ hγ v hv hval
    refine ⟨PeriodicTable.finiteOnly (max N (cutoff b c + 1)) test, Nat.zero_lt_one,
      hits_finite_table _ _ ht _ fun m hm => ?_⟩
    exact expanding_cutoff χ S H γ v hv N b c l a d t ht' hl ha hd' hmass m
      ((hits_divided χ S he m).mp hm).2
  exact ⟨PeriodicTable.finiteOnly M test, Nat.zero_lt_one, hits_finite_table _ _ ht M (hd h)⟩

end Q474.Arithmetic
