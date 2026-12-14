import Mathlib

namespace Q475

/-- The additive coordinates are rationally independent modulo the base. -/
def FullRankOver {n : ℕ} (Γ : Submodule ℚ ℂ) (x : Fin n → ℂ) : Prop :=
  LinearIndependent ℚ (fun i => Γ.mkQ (x i))

/-- Clearing denominators in the quotient identifies rank failure with a
nonzero integer row whose value lies in the base. -/
theorem fullRankOver_iff {n : ℕ} {Γ : Submodule ℚ ℂ} {x : Fin n → ℂ} :
    FullRankOver Γ x ↔
      ∀ u : Fin n → ℤ, u ≠ 0 → (∑ i, (u i : ℂ) * x i) ∉ Γ := by
  rw [FullRankOver, ← LinearIndependent.iff_fractionRing ℤ ℚ,
    Fintype.linearIndependent_iff]
  have hrow (u : Fin n → ℤ) :
      (∑ i, u i • Γ.mkQ (x i)) = 0 ↔ (∑ i, (u i : ℂ) * x i) ∈ Γ := by
    simp only [← map_zsmul, ← map_sum]
    simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, zsmul_eq_mul]
  constructor
  · intro h u hu hmem
    exact hu (funext (h u ((hrow u).mpr hmem)))
  · intro h u he i
    by_cases hu : u = 0
    · rw [hu, Pi.zero_apply]
    · exact (h u hu ((hrow u).mp he)).elim

/-- Independence modulo a larger base implies independence modulo a smaller one. -/
theorem fullRankOver_mono {n : ℕ} {Γ Δ : Submodule ℚ ℂ} {x : Fin n → ℂ}
    (h : Γ ≤ Δ) (hx : FullRankOver Δ x) : FullRankOver Γ x := by
  exact fullRankOver_iff.mpr fun u hu hmem => fullRankOver_iff.mp hx u hu (h hmem)

end Q475
