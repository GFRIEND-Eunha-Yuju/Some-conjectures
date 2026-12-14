import Q474.Counter.TimeHeight
import Q474.Counter.ContactCount
import Q474.Counter.BoundaryPrimes
import Q474.Counter.TargetCount

/-! The radical bound needs a linear height gap only on the selected
projected support. The other factors may be pure time polynomials. -/

open OAI.NumberTheory.Transcendence.Arith Filter
open scoped NumberField Classical

namespace Q474.Counter
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
    {σ : Fin n → Type} [∀ i, Fintype (σ i)]

theorem time_good_places (x c : ∀ i, σ i → K) (hx : ∀ i j, x i j ≠ 0) :
    ∃ T : Finset (FinPlace K), ∀ v : FinPlace K, v ∉ T →
      (∀ i j, v.abv (c i j) ≤ 1) ∧ (∀ i j, v.abv (x i j) = 1) := by
  have hc : ∀ᶠ v : FinPlace K in cofinite, ∀ i j, v.abv (c i j) ≤ 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      Place.eventually_iff_fin.mp (Place.eventually_le_one (c i j))
  have hu : ∀ᶠ v : FinPlace K in cofinite, ∀ i j, v.abv (x i j) = 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      Place.eventually_iff_fin.mp (Place.eventually_one (hx i j))
  refine ⟨(eventually_cofinite.mp (hc.and hu)).toFinset, ?_⟩
  intro v hv
  rw [Set.Finite.mem_toFinset] at hv
  exact not_not.mp hv

variable [∀ i, Nonempty (σ i)]

set_option maxHeartbeats 500000 in
theorem time_isolation (T : Finset (FinPlace K)) (m : ℕ) (hm : 0 < m)
    (d : ∀ i, σ i → ℤ) (x c y : ∀ i, σ i → K)
    (hy : ∀ i j, y i j = (m : K) ^ d i j * x i j ^ m)
    (hc : ∀ v : FinPlace K, v ∉ T →
      (∀ i j, v.abv (c i j) ≤ 1) ∧ (∀ i j, v.abv (x i j) = 1))
    (z : Fin n → K) (hz : ∀ i, z i ≠ 0) (he : ∀ i, z i = ∑ j, c i j * y i j)
    (loss : ℝ) (h : ∑ i, projectiveHeight (y i) ≤ radical (radicalPlaces T m z hz) z + loss)
    (i : Fin n)
    (hgap : 2 * (loss + ∑ j, localCost (coeffError (c j))) +
      (∑ j, ((d i j).natAbs : ℝ)) * Real.log m < (m : ℝ) * projectiveHeight (x i)) :
    ∃ v : FinPlace K, v ∉ T ∧ v.valuation K (m : K) = 1 ∧
      (placeOrder v K).ord (z i) = 1 ∧ ∀ r, r ≠ i → (placeOrder v K).ord (z r) = 0 := by
  let V := radicalPlaces T m z hz
  have hgood (v : FinPlace K) (hv : v ∈ V) := (mem_radicalPlaces T m z hz v).mp hv
  have hu (v : FinPlace K) (hv : v ∈ V) (r : Fin n) :
      (Place.fin v).abvMax (y r) = 1 := by
    have hunit := (hc v (hgood v hv).1).2 r
    simp only [Place.abvMax, Place.abv_fin, hy, map_mul, map_pow, map_zpow₀, hunit,
      abv_eq_one_of_valuation v (hgood v hv).2.1, one_zpow, one_pow, one_mul, ciSup_const]
  have hn (r : Fin n) : y r ≠ 0 := by
    intro hzero
    apply hz r
    rw [he r, hzero]
    simp
  have hval : (fun r => ∑ j, c r j * y r j) = z := funext fun r => (he r).symm
  have hheight (r : Fin n) : absoluteHeight (y r) = projectiveHeight (y r) :=
    (projectiveHeight_eq (Set.finite_range _)).symm
  let D := targetValues V σ y c loss hn
    (fun r => (he r) ▸ hz r) (fun v hv => (hc v (hgood v hv).1).1) hu
    (by rw [hval]; simpa only [hheight] using h)
  have hh := (abs_sub_le_iff.mp (remove_time_height (d i) (x i) m hm)).2
  rw [show (fun j => (m : K) ^ d i j * x i j ^ m) = y i from
    funext fun j => (hy i j).symm] at hh
  have gap : 2 * (loss + ∑ j, localCost (coeffError (c j))) < absoluteHeight (y i) := by
    rw [hheight]
    linarith only [hgap,hh]
  obtain ⟨v,hv,hi,hr⟩ := Q474.place_isolation D.places (fun r => ∑ j, c r j * y r j)
    D.weight i D.nonneg D.integral D.remainder D.totalHeight (D.height i) D.cost D.losses
    D.remainder_nonneg (D.part i) D.full D.global_bound gap
  refine ⟨v,(hgood v hv).1,(hgood v hv).2.1,?_,?_⟩
  · rw [he]; exact hi
  · intro r hr'
    rw [he]
    exact hr r hr'

end Q474.Counter
