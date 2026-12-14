import Mathlib

namespace Q475

open MvPolynomial

theorem aeval_apply_point {n : ℕ} {W : Type} (f : Fin n → W → ℂ)
    (p : MvPolynomial (Fin n) ℂ) (w : W) :
    aeval f p w = eval (fun i => f i w) p :=
  comp_aeval_apply f (Pi.evalAlgHom ℂ (fun _ : W => ℂ) w) p

/-- A new coordinate with infinitely many values on each fiber cannot
satisfy a nonzero polynomial relation with the pulled-back coordinates. -/
theorem independent_cons_of_infinite_fibers {m : ℕ} {V W : Type} (π : W → V)
    (g : Fin m → V → ℂ) (u : W → ℂ)
    (hg : AlgebraicIndependent ℂ (fun i => g i ∘ π))
    (hu : ∀ w : W, Set.Infinite (u '' {z | π z = π w})) :
    AlgebraicIndependent ℂ (Fin.cons u (fun i => g i ∘ π) : Fin (m+1) → W → ℂ) := by
  refine algebraicIndependent_iff.mpr ?_
  intro p hp
  have fiber (w : W) :
      Polynomial.map (eval (fun i => g i (π w))) (finSuccEquiv ℂ m p) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (hu w).mono ?_
    rintro _ ⟨z, hz, rfl⟩
    change π z = π w at hz
    change Polynomial.eval (u z)
      (Polynomial.map (eval (fun i => g i (π w))) (finSuccEquiv ℂ m p)) = 0
    rw [← eval_eq_eval_mv_eval']
    have hpoint := congrFun hp z
    rw [aeval_apply_point] at hpoint
    have heq :
        (fun i => (Fin.cons u (fun k => g k ∘ π) : Fin (m+1) → W → ℂ) i z) =
          (Fin.cons (u z) (fun k => g k (π w)) : Fin (m+1) → ℂ) := by
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ k => simp [hz]
    rw [heq] at hpoint
    exact hpoint
  apply (finSuccEquiv ℂ m).injective
  rw [map_zero]
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_zero]
  apply hg.eq_zero_of_aeval_eq_zero
  funext w
  rw [aeval_apply_point]
  simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Function.comp_apply,
    Pi.zero_apply] using congrArg (fun q : Polynomial ℂ => q.coeff k) (fiber w)

end Q475
