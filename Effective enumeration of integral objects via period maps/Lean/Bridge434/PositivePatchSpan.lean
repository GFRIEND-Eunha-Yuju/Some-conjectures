import PositiveGenericKernel
import Mathlib

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta MvPolynomial
namespace Positive
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

private theorem polynomial_span {k L σ : Type} [Field k] [Field L] [Algebra k L]
    (u : σ → L) {m : ℕ} (v : Fin m → L) (w : L)
    (h : ∀ (F : Type) [Field F] [Algebra k F] (x : σ → F),
      RingHom.ker (aeval (R := k) u) ≤ RingHom.ker (aeval (R := k) x) →
      ∃ p : MvPolynomial σ k, aeval x p ≠ 0 ∧
        ∃ c : Fin m → MvPolynomial σ k, aeval u p * w = ∑ j, aeval u (c j) * v j) :
    ∃ c : Fin m → MvPolynomial σ k, w = ∑ j, aeval u (c j) * v j := by
  let D : Ideal (MvPolynomial σ k) :=
    { carrier := {p | ∃ c : Fin m → MvPolynomial σ k,
        aeval u p * w = ∑ j, aeval u (c j) * v j}
      zero_mem' := ⟨fun _ => 0, by simp⟩
      add_mem' := by
        rintro p q ⟨c,hc⟩ ⟨d,hd⟩
        refine ⟨fun j => c j + d j, ?_⟩
        simp only [map_add, add_mul, hc, hd, Finset.sum_add_distrib]
      smul_mem' := by
        rintro p q ⟨c,hc⟩
        refine ⟨fun j => p * c j, ?_⟩
        simp only [smul_eq_mul, map_mul, mul_assoc, hc, Finset.mul_sum] }
  have hD : D = ⊤ := by
    by_contra hne
    obtain ⟨M,hM,hsub⟩ := Ideal.exists_le_maximal D hne
    letI : M.IsMaximal := hM
    letI := Ideal.Quotient.field M
    let q : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k ⧸ M) := Ideal.Quotient.mkₐ k M
    let x := fun j => q (X j)
    have he : aeval x = q := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [aeval_X]
    have hk : RingHom.ker (aeval (R := k) u) ≤ RingHom.ker (aeval (R := k) x) := by
      rw [he]
      intro p hp
      change aeval u p = 0 at hp
      change Ideal.Quotient.mk M p = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hsub
        (show p ∈ D from ⟨fun _ => 0, by simp [hp]⟩))
    obtain ⟨p,hp,hc⟩ := h _ x hk
    apply hp
    rw [he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hsub (show p ∈ D from hc))
  have one : (1 : MvPolynomial σ k) ∈ D := by rw [hD]; trivial
  change ∃ c : Fin m → MvPolynomial σ k,
    aeval u (1 : MvPolynomial σ k) * w = ∑ j, aeval u (c j) * v j at one
  simpa only [map_one, one_mul] using one

theorem patch_span {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ Sp k} (P : Patch π) [Nonempty P.U] {m : ℕ} (v : Fin m → X.Fn) (w : X.Fn) :
    letI := π.spFn.toAlgebra
    (∀ (F : Type) [Field F] [Algebra k F] (x : X.pt F),
      π.pt x = Sp.pt (algebraMap k F) → x.support ∈ P.U →
      ∃ p : MvPolynomial (Fin P.n) k, aeval (P.ev x) p ≠ 0 ∧
        ∃ c : Fin m → MvPolynomial (Fin P.n) k,
          aeval (P.ev X.ptFn) p * w = ∑ j, aeval (P.ev X.ptFn) (c j) * v j) →
    ∃ c : Fin m → MvPolynomial (Fin P.n) k, w = ∑ j, aeval (P.ev X.ptFn) (c j) * v j := by
  letI := π.spFn.toAlgebra
  intro h
  apply polynomial_span (P.ev X.ptFn) v w
  intro F _ _ x hx
  rw [← generic_kernel P] at hx
  obtain ⟨y,hy,hu,rfl⟩ := (P.ideal_le_ker_iff x).mp hx
  exact h F y hy hu

#print axioms patch_span
end Positive
