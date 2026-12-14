import Q473.DepthBridge.FiniteModels

/-! At level zero the thickening is the full lattice and the quotient is trivial. -/

namespace Q473.DepthBridge

open Q473.Limit
open scoped Pointwise

theorem isogenyData_zero_level {p : ℕ} [Fact p.Prime] {N σ : Type}
    [Fintype N] [Fintype σ] (A : σ → Matrix N N ℤ) (r : ℕ)
    (W : Submodule ℚ_[p] (Fin r × N → ℚ_[p]))
    (hid : ∃ c : Fin r → Fin r → σ → ℤ_[p], ∀ x,
      Q473.Rank.integralBlockAction A (RingHom.id ℤ_[p]) c x = x) :
    HasIsogenyData A (thickening (padicLattice p (Fin r × N)) W (p : ℚ_[p]) 0) 0 1 := by
  obtain ⟨c, hc⟩ := hid
  refine ⟨LinearMap.id, LinearMap.id, LinearMap.id, 0, c, ?_, ?_, ?_, ?_, ?_, hc⟩
  · intro x
    simp only [LinearMap.id_apply, pow_zero, one_smul]
  · intro x
    simp only [LinearMap.id_apply, pow_zero, one_smul]
  · rw [pow_zero, LinearMap.range_id]
    exact Nat.card_unique
  · exact le_of_eq (pow_zero p)
  · intro x
    rw [Q473.Rank.torsionReduction_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Q473.Rank.mem_multipleLattice_iff]
    constructor
    · intro _
      rw [thickening, Set.mem_preimage, pow_zero, one_smul]
      exact Set.mem_add.mpr ⟨0, ⟨W.zero_mem, Metric.mem_closedBall_self zero_le_one⟩,
        _, (padicLatticeEquiv p (Fin r × N) x).property, zero_add _⟩
    · intro _
      exact ⟨x, by simp only [LinearMap.id_apply, pow_zero, one_smul]⟩

end Q473.DepthBridge
