import Mathlib

open MvPolynomial
namespace Positive

theorem clear_denominator {k I : Type} [Field k] (i : I)
    (P : MvPolynomial (Option I) k) :
    ∃ (N : ℕ) (c : MvPolynomial I k), ∀ (L : Type) [Field L] [Algebra k L]
      (u : I → L) (z : L), u i * z = 1 →
      aeval u c = u i ^ N * aeval (fun j : Option I => j.elim z u) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, C a, ?_⟩
    intro L _ _ u z _
    simp
  | add P Q hP hQ =>
    obtain ⟨N,c,hc⟩ := hP
    obtain ⟨M,d,hd⟩ := hQ
    refine ⟨N + M, X i ^ M * c + X i ^ N * d, ?_⟩
    intro L _ _ u z hz
    rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_X, hc L u z hz,
      hd L u z hz, map_add, pow_add]
    ring
  | mul_X P j hP =>
    obtain ⟨N,c,hc⟩ := hP
    cases j with
    | some j =>
      refine ⟨N, c * X j, ?_⟩
      intro L _ _ u z hz
      rw [map_mul, aeval_X, hc L u z hz, map_mul, aeval_X]
      exact mul_assoc _ _ _
    | none =>
      refine ⟨N + 1, c, ?_⟩
      intro L _ _ u z hz
      rw [hc L u z hz, map_mul, aeval_X, pow_succ]
      change _ = u i ^ N * u i * (aeval (fun j : Option I => j.elim z u) P * z)
      rw [mul_mul_mul_comm, hz, mul_one]

#print axioms clear_denominator
end Positive
