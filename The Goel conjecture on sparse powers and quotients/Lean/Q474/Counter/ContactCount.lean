import Q474.Counter.IndexWeight
import Q474.AssembleMass

/-! The actual absolutely normalized truncated counting function of the
solver, estimated from its reduction test at each good place. -/

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Solvers
open AlgebraicGeometry CategoryTheory Finset
open scoped NumberField Classical

namespace Q474.Counter
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def radicalPlaces (T : Finset (FinPlace K)) (m : ℕ)
    (z : Fin n → K) (hz : ∀ i, z i ≠ 0) : Finset (FinPlace K) :=
  ((finite_nonunits (prod_ne_zero_iff.mpr (fun i _ => hz i) :
    (∏ i, z i) ≠ 0)).toFinset).filter
    (fun v => v ∉ T ∧ v.valuation K (m : K) = 1 ∧ v.valuation K (∏ i, z i) < 1)

theorem mem_radicalPlaces (T : Finset (FinPlace K)) (m : ℕ)
    (z : Fin n → K) (hz : ∀ i, z i ≠ 0) (v : FinPlace K) :
    v ∈ radicalPlaces T m z hz ↔
      v ∉ T ∧ v.valuation K (m : K) = 1 ∧ v.valuation K (∏ i, z i) < 1 := by
  unfold radicalPlaces
  rw [mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  exact ⟨And.right, fun h => ⟨h.2.2.ne, h⟩⟩

theorem order_pos_of_reduction (v : FinPlace K) {a : K} (ha : a ≠ 0)
    (h : v.valuation K a < 1) : 0 < ((placeOrder v K).ord a).toNat := by
  have hv := (v.valuation K).ne_zero_iff.mpr ha
  have hl : WithZero.log (v.valuation K a) < 0 := by
    rwa [WithZero.log_lt_iff_lt_exp hv, WithZero.exp_zero]
  change 0 < (-WithZero.log (v.valuation K a)).toNat
  omega

theorem radical_eq_weight (T : Finset (FinPlace K)) (m : ℕ)
    (z : Fin n → K) (hz : ∀ i, z i ≠ 0) :
    radical (radicalPlaces T m z hz) z = ∑ v ∈ radicalPlaces T m z hz, primeWeight v := by
  unfold radical
  refine sum_congr rfl fun v hv => if_pos ?_
  have hp := ((mem_radicalPlaces T m z hz v).mp hv).2.2
  rw [map_prod] at hp
  have he : ∃ i, v.valuation K (z i) < 1 := by
    by_contra! hn
    exact hp.not_ge (one_le_prod₀ (fun i _ => hn i))
  obtain ⟨i, hi⟩ := he
  exact lt_of_lt_of_le (order_pos_of_reduction v (hz i) hi)
    (single_le_sum (f := fun j => ((placeOrder v K).ord (z j)).toNat)
      (fun j _ => Nat.zero_le _) (mem_univ i))

private theorem weight_union (A B : Finset (FinPlace K)) :
    ∑ v ∈ A ∪ B, primeWeight v ≤ (∑ v ∈ A, primeWeight v) + ∑ v ∈ B, primeWeight v := by
  have hn : 0 ≤ ∑ v ∈ A ∩ B, primeWeight v := sum_nonneg (fun v _ => primeWeight_nonneg v)
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right hn

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    {π : X ⟶ Sp k} {D : Set X}

theorem contact_count_cover (t : Contact π D) (x : X.pt K)
    (T V : Finset (FinPlace K)) (m : ℕ) (hm : 0 < m)
    (h : ∀ v : FinPlace K, v ∉ T → v.valuation K (m : K) = 1 → t.hit x v → v ∈ V) :
    t.count x ≤ (∑ v ∈ V, primeWeight v) + (Real.log m + ∑ v ∈ T, primeWeight v) := by
  let A := V ∪ (indexPlaces T m hm ∪ T)
  have hcover (v : FinPlace K) (hv : t.hit x v) : v ∈ A := by
    by_cases ht : v ∈ T
    · exact mem_union_right _ (mem_union_right _ ht)
    by_cases hu : v.valuation K (m : K) = 1
    · exact mem_union_left _ (h v ht hu hv)
    exact mem_union_right _ (mem_union_left _ ((mem_indexPlaces T m hm v).mpr ⟨hu,ht⟩))
  unfold Contact.count
  rw [finsum_eq_sum_of_support_subset _ (s := A), sum_div]
  · refine le_trans ?_ ((weight_union V (indexPlaces T m hm ∪ T)).trans
      (add_le_add le_rfl ((weight_union _ T).trans
        (add_le_add (index_weight_outside T m hm) le_rfl))))
    refine sum_le_sum fun v _ => ?_
    split_ifs
    · exact le_rfl
    · rw [zero_div]
      exact primeWeight_nonneg v
  · intro v hv
    exact hcover v (by by_contra hn; exact hv (if_neg hn))

theorem boundary_count (t : Contact π D) (x : X.pt K)
    (T : Finset (FinPlace K)) (m : ℕ) (hm : 0 < m)
    (h : ∀ v : FinPlace K, v ∉ T → v.valuation K (m : K) = 1 → ¬ t.hit x v) :
    t.count x ≤ Real.log m + ∑ v ∈ T, primeWeight v := by
  simpa only [sum_empty, zero_add] using
    contact_count_cover t x T ∅ m hm (fun v ht hu hv => (h v ht hu hv).elim)

theorem divisor_count (t : Contact π D) (x : X.pt K)
    (T : Finset (FinPlace K)) (m : ℕ) (hm : 0 < m)
    (z : Fin n → K) (hz : ∀ i, z i ≠ 0)
    (h : ∀ v : FinPlace K, v ∉ T → v.valuation K (m : K) = 1 →
      t.hit x v → v.valuation K (∏ i, z i) < 1) :
    t.count x ≤ radical (radicalPlaces T m z hz) z +
      (Real.log m + ∑ v ∈ T, primeWeight v) := by
  rw [radical_eq_weight]
  exact contact_count_cover t x T _ m hm fun v ht hu hv =>
    (mem_radicalPlaces T m z hz v).mpr ⟨ht, hu, h v ht hu hv⟩

/-- If all exceptional places were put on the solver's exclusion list, their
weight costs nothing. Keep them out of the output set of good primes. -/
theorem divisor_count_excluded (t : Contact π D) (x : X.pt K)
    (T : Finset (FinPlace K)) (m : ℕ) (hm : 0 < m)
    (z : Fin n → K) (hz : ∀ i, z i ≠ 0)
    (hex : ∀ v ∈ T, ¬ t.hit x v)
    (h : ∀ v : FinPlace K, v ∉ T → v.valuation K (m : K) = 1 →
      t.hit x v → v.valuation K (∏ i, z i) < 1) :
    t.count x ≤ radical (radicalPlaces T m z hz) z + Real.log m := by
  rw [radical_eq_weight]
  have hc := contact_count_cover t x ∅ (radicalPlaces T m z hz) m hm (by
    intro v _ hu hv
    have ht : v ∉ T := fun hmem => hex v hmem hv
    exact (mem_radicalPlaces T m z hz v).mpr ⟨ht, hu, h v ht hu hv⟩)
  simpa only [sum_empty, add_zero] using hc

theorem boundary_count_excluded (t : Contact π D) (x : X.pt K)
    (T : Finset (FinPlace K)) (m : ℕ) (hm : 0 < m)
    (hex : ∀ v ∈ T, ¬ t.hit x v)
    (h : ∀ v : FinPlace K, v ∉ T → v.valuation K (m : K) = 1 → ¬ t.hit x v) :
    t.count x ≤ Real.log m := by
  have hc := boundary_count t x ∅ m hm (by
    intro v _ hu hv
    exact h v (fun hmem => hex v hmem hv) hu hv)
  simpa only [sum_empty, add_zero] using hc

end
end Q474.Counter
