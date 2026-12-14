import Mathlib

/-! Continuity of a Tate representation from its finite levels. -/

namespace Q473.PrimeBridge

open Filter Topology

/-- Local constancy at every positive level implies continuity over the
p-adic integers. The source need only be a topological space. -/
theorem continuous_tate_of_levelwise {p : ℕ} [Fact p.Prime] {N Γ : Type*}
    [Fintype N] [DecidableEq N] [TopologicalSpace Γ]
    (τ : Γ → Matrix.GeneralLinearGroup N ℤ_[p])
    (h : ∀ (z : Γ) (n : ℕ), 0 < n → ∀ᶠ y in 𝓝 z,
      (τ y).val.map (PadicInt.toZModPow n) = (τ z).val.map (PadicInt.toZModPow n)) :
    Continuous τ := by
  letI : CompactSpace (Matrix N N ℤ_[p]) :=
    inferInstanceAs (CompactSpace (N → N → ℤ_[p]))
  letI : CompactSpace (Matrix.GeneralLinearGroup N ℤ_[p]) := by infer_instance
  have hval : Continuous (fun g : Matrix.GeneralLinearGroup N ℤ_[p] => g.val) :=
    Units.continuous_val
  have hind : IsInducing (fun g : Matrix.GeneralLinearGroup N ℤ_[p] => g.val) :=
    ⟨(hval.isClosedEmbedding (fun _ _ e => Units.ext e)).eq_induced⟩
  apply hind.continuous_iff.mpr
  change Continuous (fun y : Γ => fun a b => (τ y).val a b)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  refine continuous_iff_continuousAt.mpr fun z => ?_
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : ‖(p : ℤ_[p])‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd _).mpr (dvd_refl _)
  have hpow : ∀ᶠ n : ℕ in atTop, ‖(p : ℤ_[p])‖ ^ n < ε :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).eventually
      (gt_mem_nhds hε)
  obtain ⟨n, hn, hnpos⟩ := (hpow.and (eventually_gt_atTop 0)).exists
  filter_upwards [h z n hnpos] with y hy
  have heq : PadicInt.toZModPow n ((τ y).val a b) =
      PadicInt.toZModPow n ((τ z).val a b) :=
    congrArg (fun M : Matrix N N (ZMod (p ^ n)) => M a b) hy
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton] at heq
  obtain ⟨t, ht⟩ := heq
  change dist ((τ y).val a b) ((τ z).val a b) < ε
  rw [dist_eq_norm, ht]
  calc
    ‖(p : ℤ_[p]) ^ n * t‖ ≤ ‖(p : ℤ_[p]) ^ n‖ * ‖t‖ := norm_mul_le _ _
    _ ≤ ‖(p : ℤ_[p]) ^ n‖ := mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
    _ ≤ ‖(p : ℤ_[p])‖ ^ n := norm_pow_le' _ hnpos
    _ < ε := hn

end Q473.PrimeBridge
