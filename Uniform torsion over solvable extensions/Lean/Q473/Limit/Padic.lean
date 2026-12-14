import Mathlib

/-! The standard integral lattice in a finite product of p-adic fields. -/

namespace Q473.Limit

open Filter
open scoped Topology

variable (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι]

/-- The closed unit ball in the coordinate supremum norm. -/
noncomputable def padicLattice : Set (ι → ℚ_[p]) := Metric.closedBall 0 1

theorem mem_padicLattice_iff (v : ι → ℚ_[p]) :
    v ∈ padicLattice p ι ↔ ∀ i, ‖v i‖ ≤ 1 := by
  rw [padicLattice, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]

/-- The topological and scalar hypotheses for the rational image argument
hold on the standard lattice, for every subspace of the rational space. -/
theorem padicLattice_conditions (W : Submodule ℚ_[p] (ι → ℚ_[p])) :
    IsCompact (padicLattice p ι) ∧
    padicLattice p ι ∈ 𝓝 (0 : ι → ℚ_[p]) ∧
    IsClosed ((W : Set (ι → ℚ_[p])) ∩ padicLattice p ι) ∧
    (∀ v ∈ padicLattice p ι, (p : ℚ_[p]) • v ∈ padicLattice p ι) ∧
    (p : ℚ_[p]) ≠ 0 ∧ Tendsto (fun k : ℕ => (p : ℚ_[p]) ^ k) atTop (𝓝 0) := by
  have hnorm : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hT : IsCompact (padicLattice p ι) := isCompact_closedBall _ _
  refine ⟨hT, Metric.closedBall_mem_nhds _ zero_lt_one,
    W.closed_of_finiteDimensional.inter hT.isClosed, ?_,
    Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero,
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm⟩
  intro v hv
  rw [padicLattice, mem_closedBall_zero_iff] at hv ⊢
  rw [norm_smul]
  calc
    ‖(p : ℚ_[p])‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg v)
    _ ≤ 1 := by rwa [one_mul]

/-- Coordinatewise inclusion identifies integral vectors with the lattice. -/
noncomputable def padicLatticeEquiv : (ι → ℤ_[p]) ≃ ↥(padicLattice p ι) where
  toFun v := ⟨fun i => (v i : ℚ_[p]), (mem_padicLattice_iff p ι _).mpr
    (fun i => (v i).property)⟩
  invFun v i := ⟨v.val i, (mem_padicLattice_iff p ι v.val).mp v.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Compatibility needed when transporting isogeny bounds to lattice maps. -/
theorem padicLatticeEquiv_nsmul (m : ℕ) (v : ι → ℤ_[p]) :
    (padicLatticeEquiv p ι (m • v) : ι → ℚ_[p]) =
      m • (padicLatticeEquiv p ι v : ι → ℚ_[p]) := by
  funext i
  change ((m • v i : ℤ_[p]) : ℚ_[p]) = m • (v i : ℚ_[p])
  rw [nsmul_eq_mul, nsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_natCast]

end Q473.Limit
