import HamiltonFactorCore
import HamiltonFactorReach
import HamiltonFactorSwap

namespace Q404
open scoped Classical

/-- Lo and Patel, Theorem 25. The cycles of the resulting 1-factor all have
length at least ξ times half of the order of the digraph. -/
theorem long_factor {α : Type} [Fintype α] (E : α → α → Prop) (ν τ γ ξ : ℝ)
    (hn : 32 < Fintype.card α * ν ^ 3) (hv : 0 < ν) (ht : ν ≤ τ)
    (hg : 2 * τ + ξ < γ) (hγ : γ < 1) (hξ : 0 < ξ) (hsmall : ξ < ν^2/4)
    (hex : Robust E ν τ) (hout : MinDegree E γ) (hin : MinDegree (flip E) γ) :
    ∃ σ : Equiv.Perm α, (∀ i, E i (σ i)) ∧ ∀ i, ξ * Fintype.card α / 2 ≤
      ((Finset.univ.filter fun j => σ.SameCycle i j).card : ℝ) := by
  have hn' : 0 < (Fintype.card α : ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hv.le 3)]
  exact long_factor_core E ξ hξ (hex.perfect hout hin (mul_pos hv hn') (by linarith))
    (reach_end E ν τ γ ξ hn hv ht hg hγ hξ hsmall hex hout hin) swap_safe

#print axioms long_factor
end Q404
