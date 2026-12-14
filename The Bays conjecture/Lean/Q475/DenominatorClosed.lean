import Q475.DenominatorBase
import Q475.RotundBase

namespace Q475

/-- Group monomials by their exponents in the multiplicative coordinates. -/
private theorem polynomial_exp_block {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    ∃ b : ExpBlock n, ∀ p : Point n, b.total p = evalPoint p P := by
  classical
  let u (d : (Fin n ⊕ Fin n) →₀ ℕ) : Fin n → ℤ := fun i => d (Sum.inr i)
  let c (d : (Fin n ⊕ Fin n) →₀ ℕ) : MvPolynomial (Fin n) ℂ :=
    MvPolynomial.C (P.coeff d) * ∏ i : Fin n, MvPolynomial.X i ^ d (Sum.inl i)
  refine ⟨⟨P.support.image u, fun v => ∑ d ∈ P.support, if u d = v then c d else 0⟩, ?_⟩
  intro p
  simp only [ExpBlock.total, ExpBlock.term, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm, evalPoint, MvPolynomial.aeval_eq_eval,
    MvPolynomial.eval_eq' (Sum.elim p.1 p.2) P]
  refine Finset.sum_congr rfl ?_
  intro d hd
  rw [Finset.sum_eq_single_of_mem (u d) (Finset.mem_image_of_mem u hd)]
  · simp [c, character, u, Fintype.prod_sum_type, mul_assoc]
  · intro v _ hv
    rw [ite_eq_right (Ne.symm hv), map_zero, zero_mul]

theorem denominator_closed {n : ℕ} (V : Set (Point n)) (hc : TorusClosed V) :
    ExpClosed V := by
  classical
  obtain ⟨F, hF⟩ := hc
  choose b hb using (polynomial_exp_block (n := n))
  refine ⟨F.image b, ?_⟩
  intro p hp
  rw [hF p, and_iff_right hp]
  constructor
  · intro h B hB
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hB
    rw [hb P p]
    exact h P hP
  · intro h P hP
    rw [← hb P p]
    exact h (b P) (Finset.mem_image_of_mem b hP)

end Q475
