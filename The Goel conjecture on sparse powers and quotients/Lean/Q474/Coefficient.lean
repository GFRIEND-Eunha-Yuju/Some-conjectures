import Q474.LocalMass

open OAI.NumberTheory.Transcendence.Arith
open Finset
namespace Q474
variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [Nonempty ι]

noncomputable section
open scoped Classical

def coefficientBound (c : ι → K) (v : Place K) : ℝ :=
  (if v.IsInf then (Fintype.card ι : ℝ) else 1) *
    v.abvMax (fun o => Option.elim o 1 c)

theorem coefficientBound_pos (c : ι → K) (v : Place K) : 0 < coefficientBound c v := by
  unfold coefficientBound
  refine mul_pos ?_ (lt_of_lt_of_le zero_lt_one (v.one_le_abvMax_elim (Set.finite_range c)))
  split_ifs
  · exact_mod_cast Fintype.card_pos
  · exact zero_lt_one

theorem linear_bound (c x : ι → K) (v : Place K) :
    v.abv (∑ i, c i * x i) ≤ coefficientBound c v * v.abvMax x := by
  have hi (i : ι) :
      v.abv (c i * x i) ≤ v.abvMax (fun o => Option.elim o 1 c) * v.abvMax x := by
    rw [map_mul]
    exact mul_le_mul (v.le_abvMax (Place.finite_range_elim (Set.finite_range c) 1) (some i))
      (v.le_abvMax (Set.finite_range x) i) (v.abv.nonneg _) (v.abvMax_nonneg _)
  unfold coefficientBound
  split_ifs with hv
  · refine (v.abv.sum_le univ (fun i => c i * x i)).trans ?_
    have h := sum_le_sum (s := (univ : Finset ι)) fun i _ => hi i
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc] using h
  · rw [one_mul]
    refine ((v.isNonarchimedean hv).apply_sum_le_sup univ_nonempty).trans ?_
    exact sup'_le univ_nonempty _ (fun i _ => hi i)

theorem corrected_mass_nonneg (c x : ι → K) (v : Place K)
    (hx : x ≠ 0) (hs : ∑ i, c i * x i ≠ 0) :
    0 ≤ mass x (∑ i, c i * x i) v + v.weight * Real.log (coefficientBound c v) :=
  mass_with_error_nonneg x hs v _ (coefficientBound_pos c v)
    (v.abvMax_pos (Set.finite_range x) hx) (linear_bound c x v)

end
end Q474
