import Mathlib
import Q475.GrowthBasis
import Q475.GrowthBounds
import Q475.GrowthRank

open Filter

namespace Q475

variable {ι : Type} {n r : ℕ}

/-- The logarithmic growth lattice is strictly smaller in rank. Indeed,
equal rank would put a nonzero multiple of every generator into this lattice.
The finitely many generator norms would then all be at most half their maximum. -/
theorem logGrowthSubmodule_finrank_lt {s : ℕ} (F : Filter ι) [F.NeBot]
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (L : Submodule ℤ (Fin n → ℤ)) (g : Fin s → Fin n → ℤ)
    (hg : ∀ k, g k ∈ L)
    (hH : Tendsto (fun i => ‖fun k => m i (g k)‖) F atTop) :
    Module.finrank ℤ (logGrowthSubmodule F m L (fun i => ‖fun k => m i (g k)‖)) <
      Module.finrank ℤ L := by
  let H := fun i => ‖fun k => m i (g k)‖
  let K := logGrowthSubmodule F m L H
  have hKL : K ≤ L := fun _ hv => hv.1
  refine lt_of_le_of_ne (Submodule.finrank_mono hKL) ?_
  intro heq
  have hsmall : ∀ᶠ i in F, ∀ k, ‖m i (g k)‖ ≤ H i / 2 := by
    apply eventually_all.mpr
    intro k
    obtain ⟨a, ha, hmem⟩ := exists_smul_mem_of_finrank_eq hKL heq (hg k)
    obtain ⟨C, hC⟩ := hmem.2
    filter_upwards [hC, log_bound_eventually_half hH C] with i hi hhalf
    rw [map_smul] at hi
    exact (int_vector_norm_le_smul ha _).trans (hi.trans hhalf)
  obtain ⟨i, hi, hpos⟩ := (hsmall.and (hH.eventually (eventually_gt_atTop 0))).exists
  change 0 < H i at hpos
  have hle : H i ≤ H i / 2 :=
    (pi_norm_le_iff_of_nonneg (half_pos hpos).le).2 (hi)
  exact (half_lt_self hpos).not_ge hle

/-- Choose generators to measure the height of a nonzero lattice and
retain all elements with logarithmic growth in a smaller-rank lattice. -/
theorem slow_growth (U : Ultrafilter ι)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (L : Submodule ℤ (Fin n → ℤ)) (hL : L ≠ ⊥)
    (hdiv : ∀ v ∈ L, v ≠ 0 → Tendsto (fun i => ‖m i v‖) (U : Filter ι) atTop) :
    ∃ (s : ℕ) (g : Fin s → Fin n → ℤ) (K : Submodule ℤ (Fin n → ℤ)),
      (∀ k, g k ∈ L) ∧
      (∀ v ∈ L, ∃ a : Fin s → ℤ, v = ∑ k, a k • g k) ∧
      K ≤ L ∧ Module.finrank ℤ K < Module.finrank ℤ L ∧
      Tendsto (fun i => ‖fun k => m i (g k)‖) (U : Filter ι) atTop ∧
      (∀ v ∈ L, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖m i v‖ ≤ C * ‖fun k => m i (g k)‖) ∧
      ∀ v ∈ L, (∃ C : ℝ, ∀ᶠ i in (U : Filter ι),
        ‖m i v‖ ≤ C * Real.log (2 + ‖fun k => m i (g k)‖)) → v ∈ K := by
  obtain ⟨s, g, hg, hspan⟩ := growth_generators L
  have hne : ∃ k, g k ≠ 0 := by
    by_contra! hz
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    obtain ⟨a, ha⟩ := hspan v hv
    exact hv0 (by simpa [hz] using ha)
  obtain ⟨k, hk⟩ := hne
  have hH : Tendsto (fun i => ‖fun j => m i (g j)‖) (U : Filter ι) atTop :=
    tendsto_atTop_mono (fun i => norm_le_pi_norm (fun j => m i (g j)) k) (hdiv _ (hg k) hk)
  refine ⟨s, g, logGrowthSubmodule (U : Filter ι) m L (fun i => ‖fun j => m i (g j)‖),
    hg, hspan, fun _ hv => hv.1, logGrowthSubmodule_finrank_lt _ m L g hg hH,
    hH, ?_, fun _ hv h => ⟨hv, h⟩⟩
  intro v hv
  obtain ⟨a, ha⟩ := hspan v hv
  rw [ha]
  exact ⟨∑ j, ‖a j‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, generator_norm_bound m g a⟩

end Q475
