import Mathlib
import Q476.AlgoInterval

namespace Q476.Growth

open NumberField Algo Filter
open scoped Topology

/-- An integer weight acts on both endpoints and reverses their order if negative. -/
private def weightedInterval (m : ℤ) (a : RatInterval) : RatInterval :=
  if 0 ≤ m then
    ⟨fun n => (m : ℚ) * a.lower n, fun n => (m : ℚ) * a.upper n⟩
  else
    ⟨fun n => (m : ℚ) * a.upper n, fun n => (m : ℚ) * a.lower n⟩

private theorem weightedInterval_encloses (m : ℤ) {a : RatInterval} {x : ℝ}
    (h : a.Encloses x) : (weightedInterval m a).Encloses ((m : ℝ) * x) := by
  have fixed : Tendsto (fun _ : ℕ => (m : ℝ)) atTop (𝓝 (m : ℝ)) := tendsto_const_nhds
  by_cases hm : 0 ≤ m
  · have nonneg : 0 ≤ (m : ℝ) := by exact_mod_cast hm
    rw [weightedInterval, if_pos hm]
    apply RatInterval.Encloses.of_tendsto
    · intro n
      simp only [Rat.cast_mul, Rat.cast_intCast]
      exact ⟨mul_le_mul_of_nonneg_left (h.bounds n).1 nonneg,
        mul_le_mul_of_nonneg_left (h.bounds n).2 nonneg⟩
    · simpa only [Rat.cast_mul, Rat.cast_intCast] using fixed.mul h.lower_tendsto
    · simpa only [Rat.cast_mul, Rat.cast_intCast] using fixed.mul h.upper_tendsto
  · have nonpos : (m : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hm)
    rw [weightedInterval, if_neg hm]
    apply RatInterval.Encloses.of_tendsto
    · intro n
      simp only [Rat.cast_mul, Rat.cast_intCast]
      exact ⟨mul_le_mul_of_nonpos_left (h.bounds n).2 nonpos,
        mul_le_mul_of_nonpos_left (h.bounds n).1 nonpos⟩
    · simpa only [Rat.cast_mul, Rat.cast_intCast] using fixed.mul h.upper_tendsto
    · simpa only [Rat.cast_mul, Rat.cast_intCast] using fixed.mul h.lower_tendsto

variable {r : ℕ}

private def sumIntervals (u : Fin r → RatInterval) (indices : Finset (Fin r)) :
    RatInterval :=
  ⟨fun n => ∑ j ∈ indices, (u j).lower n, fun n => ∑ j ∈ indices, (u j).upper n⟩

private theorem sumIntervals_encloses {u : Fin r → RatInterval} {x : Fin r → ℝ}
    (h : ∀ j, (u j).Encloses (x j)) (indices : Finset (Fin r)) :
    (sumIntervals u indices).Encloses (∑ j ∈ indices, x j) := by
  induction indices using Finset.induction_on with
  | empty =>
    simpa only [sumIntervals, Finset.sum_empty, RatInterval.constant, Rat.cast_zero] using
      RatInterval.constant_encloses 0
  | @insert j indices hj ih =>
    simpa only [sumIntervals, Finset.sum_insert hj, RatInterval.add] using (h j).add ih

/-- Compute each endpoint from a fixed table of basis intervals and integer coordinates. -/
def linearInterval (s : Fin r → ℤ) (u : Fin r → RatInterval) : RatInterval :=
  sumIntervals (fun j => weightedInterval (s j) (u j)) Finset.univ

variable {K : Type*} [Field K] [NumberField K]

private theorem linearInterval_map (b : Module.Basis (Fin r) ℤ (𝓞 K)) (y : 𝓞 K)
    (f : 𝓞 K →+ ℝ) {s : Fin r → ℤ} {u : Fin r → RatInterval}
    (coords : ∀ j, s j = b.repr y j) (h : ∀ j, (u j).Encloses (f (b j))) :
    (linearInterval s u).Encloses (f y) := by
  have expansion : ∑ j, (s j : ℝ) * f (b j) = f y := by
    have mapped := congrArg f (b.sum_repr y)
    simp only [map_sum, map_zsmul] at mapped
    simpa only [coords, zsmul_eq_mul] using mapped
  rw [← expansion]
  exact sumIntervals_encloses (fun j => weightedInterval_encloses (s j) (h j)) Finset.univ

theorem linearInterval_re (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (e : K →+* ℂ) (y : 𝓞 K) {s : Fin r → ℤ} {u : Fin r → RatInterval}
    (coords : ∀ j, s j = b.repr y j)
    (h : ∀ j, (u j).Encloses (e (b j : K)).re) :
    (linearInterval s u).Encloses (e (y : K)).re := by
  exact linearInterval_map b y
    { toFun := fun z => (e (z : K)).re
      map_zero' := by simp [RingOfIntegers.coe_eq_algebraMap]
      map_add' := by intros; simp [RingOfIntegers.coe_eq_algebraMap] } coords h

theorem linearInterval_im (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (e : K →+* ℂ) (y : 𝓞 K) {s : Fin r → ℤ} {u : Fin r → RatInterval}
    (coords : ∀ j, s j = b.repr y j)
    (h : ∀ j, (u j).Encloses (e (b j : K)).im) :
    (linearInterval s u).Encloses (e (y : K)).im := by
  exact linearInterval_map b y
    { toFun := fun z => (e (z : K)).im
      map_zero' := by simp [RingOfIntegers.coe_eq_algebraMap]
      map_add' := by intros; simp [RingOfIntegers.coe_eq_algebraMap] } coords h

end Q476.Growth
