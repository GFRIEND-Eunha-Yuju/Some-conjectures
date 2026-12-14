import Q475.DenominatorInput
import Q475.DenominatorRows

namespace Q475

/-- For each support difference, the term in the common-exponent subspace
contributes zero to every column. The remaining term has bounded denominator. -/
theorem denominator_bound (HG : Gunaydin) {n r : ℕ}
    (β : Fin r → ℂ) (hli : LinearIndependent ℚ β)
    (B : Finset (ExpBlock n)) (hfull : Submodule.span ℚ (blockDifferences B) = ⊤) :
    ∃ N : ℕ, 0 < N ∧ ∀ Q : Fin n → Fin r → ℚ,
      (∀ b ∈ B, b.Minimal (graph (rationalPoint β Q))) →
      ∀ i j, ∃ a : ℤ, (N : ℚ) * Q i j = a := by
  apply denominator_rows (blockDifferences B) hfull
    (fun Q => ∀ b ∈ B, b.Minimal (graph (rationalPoint β Q)))
  rintro _ ⟨b, hb, v, hv, w, hw, rfl⟩
  obtain ⟨N, hN, h⟩ := HG b.support ⟨v, hv⟩ b.coeff
    (rationalPointLinear β) (exponentLinear β)
  refine ⟨N, hN, ?_⟩
  intro Q hQ j
  have hterm (u) : MvPolynomial.eval (rationalPointLinear β Q) (b.coeff u) *
      Complex.exp (exponentLinear β u Q) = b.term (graph (rationalPoint β Q)) u := by
    rw [exponentLinear_graph]
    rfl
  obtain ⟨a, ha, he⟩ := h Q
    (by simpa only [hterm] using (hQ b hb).2.2.1)
    (by simpa only [hterm] using (hQ b hb).2.2.2)
  choose z hz using ha
  refine ⟨∑ i, (v i - w i) * z i j, ?_⟩
  rw [exponentLinear_difference β hli v w Q a (he v hv w hw) j, Finset.mul_sum,
    Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, ← hz]
  ring

end Q475
