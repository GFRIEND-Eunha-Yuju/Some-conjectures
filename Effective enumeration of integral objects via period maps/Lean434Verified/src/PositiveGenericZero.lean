import PositiveDenominator

open MvPolynomial
namespace Positive

theorem generic_zero_iff {k I L : Type} [Field k] [Field L] [Algebra k L]
    (u : I → L) (i : I) (P : MvPolynomial (Option I) k) :
    (u i ≠ 0 → aeval (fun j : Option I => j.elim (u i)⁻¹ u) P = 0) ↔
      ∀ (F : Type) [Field F] [Algebra k F] (v : I → F) (z : F),
        (∀ p ∈ RingHom.ker (aeval (R := k) u), aeval v p = 0) →
        v i * z = 1 → aeval (fun j : Option I => j.elim z v) P = 0 := by
  constructor
  · intro h F _ _ v z hv hz
    have hvi : v i ≠ 0 := by
      intro he
      rw [he, zero_mul] at hz
      exact zero_ne_one hz
    have hui : u i ≠ 0 := by
      intro he
      have hx : X i ∈ RingHom.ker (aeval (R := k) u) := by
        change aeval u (X i : MvPolynomial I k) = 0
        rw [aeval_X, he]
      exact hvi (by simpa using hv (X i) hx)
    obtain ⟨N,c,hc⟩ := clear_denominator i P
    have hc0 : c ∈ RingHom.ker (aeval (R := k) u) := by
      change aeval u c = 0
      rw [hc L u (u i)⁻¹ (mul_inv_cancel₀ hui), h hui, mul_zero]
    have he := hv c hc0
    rw [hc F v z hz] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero N hvi)
  · intro h hui
    exact h L u (u i)⁻¹ (fun _ hp => hp) (mul_inv_cancel₀ hui)

#print axioms generic_zero_iff
end Positive
