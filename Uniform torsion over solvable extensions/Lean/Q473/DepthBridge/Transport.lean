import Q473.Limit.IsogenyInput

/-! Changing the integral generators while preserving the isogeny data. -/

namespace Q473.DepthBridge

open Q473.Rank Q473.Limit

/-- A change of generators over the coefficient ring transports every linear combination. -/
theorem transport_linComb {N σ τ R : Type} [Fintype σ] [Fintype τ] [CommRing R]
    (A : σ → Matrix N N ℤ) (B : τ → Matrix N N ℤ)
    (hAB : ∀ s, ∃ z : τ → R, ∀ i j, (A s i j : R) = linComb B z i j)
    (x : σ → R) : ∃ y : τ → R, linComb A x = linComb B y := by
  choose z hz using hAB
  refine ⟨fun t => ∑ s, x s * z s t, ?_⟩
  apply Matrix.ext
  intro i j
  simp only [linComb_apply, hz, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Only the coefficients of the block endomorphism change. The quotient,
reverse map, small isogeny, and its degree bound are preserved. -/
theorem transport_isogenyData {p : ℕ} [Fact p.Prime] {N I σ τ : Type}
    [Fintype N] [Fintype I] [Fintype σ] [Fintype τ]
    (A : σ → Matrix N N ℤ) (B : τ → Matrix N N ℤ)
    (hAB : ∀ s, ∃ z : τ → ℤ_[p], ∀ i j, (A s i j : ℤ_[p]) = linComb B z i j)
    {S : Set ↥(padicLattice p (I × N))} {k C : ℕ} (h : HasIsogenyData A S k C) :
    HasIsogenyData B S k C := by
  obtain ⟨q, q', α, a, c, hl, hr, hc, hb, hs, hm⟩ := h
  choose d hd using fun i j => transport_linComb A B hAB (c i j)
  refine ⟨q, q', α, a, d, hl, hr, hc, hb, hs, ?_⟩
  intro x
  rw [← hm x]
  funext i
  rw [integralBlockAction_apply, integralBlockAction_apply]
  apply Finset.sum_congr rfl
  intro j _
  change linComb B (d i.1 j.1) i.2 j.2 * x j = linComb A (c i.1 j.1) i.2 j.2 * x j
  rw [hd i.1 j.1]

end Q473.DepthBridge
