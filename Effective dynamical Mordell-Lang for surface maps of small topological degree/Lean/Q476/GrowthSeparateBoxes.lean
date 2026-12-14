import Mathlib
import Q476.GrowthGaussian

namespace Q476.Growth

open Filter Topology

/-- Choose one radius for the whole finite family. The two approximation
errors use at most two of the six radii separating distinct roots. -/
theorem separate_boxes {r : ℕ} (f : ℂ → ℂ) (hf : Continuous f) (u : Fin r → ℂ)
    (hinj : Function.Injective u) (roots : ∀ i, f (u i) = 0) :
    ∃ (ε : ℚ) (z : Fin r → ℚ × ℚ), 0 < ε ∧
      (∀ i j, i ≠ j → 4 * (ε : ℝ) < ‖gaussian (z i) - gaussian (z j)‖) ∧
      (∀ i, ‖f (gaussian (z i))‖ ^ 2 < ((ε : ℝ) ^ r) ^ 2) := by
  have nearby : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i ≠ j → 6 * t < ‖u i - u j‖ := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    have positive : 0 < ‖u i - u j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hij))
    have small : ∀ᶠ t : ℝ in 𝓝 0, t < ‖u i - u j‖ / 6 :=
      eventually_lt_nhds (div_pos positive (by norm_num))
    refine small.mono fun t ht _ => ?_
    linarith only [ht]
  obtain ⟨a, b, hab, inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp nearby
  obtain ⟨ε, hpos, hupper⟩ := exists_rat_btwn hab.2
  have hε : 0 < ε := by exact_mod_cast hpos
  have gap : ∀ i j, i ≠ j → 6 * (ε : ℝ) < ‖u i - u j‖ :=
    inside (show (ε : ℝ) ∈ Set.Ioo a b from ⟨hab.1.trans hpos, hupper⟩)
  choose z close residual using fun i => near_gaussian f hf (u i) (roots i) hε r
  refine ⟨ε, z, hε, ?_, residual⟩
  intro i j hij
  have first := dist_triangle (u i) (gaussian (z i)) (u j)
  have second := dist_triangle (gaussian (z i)) (gaussian (z j)) (u j)
  rw [dist_comm (u i) (gaussian (z i))] at first
  simp only [dist_eq_norm] at first second
  linarith only [first, second, gap i j hij, close i, close j]

end Q476.Growth
