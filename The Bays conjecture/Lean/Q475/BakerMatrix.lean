import Mathlib
import Q475.UltraConjugate

namespace Q475

/-- Separate the exponent entries after adjoining the period as the first
logarithm. Only the successor coordinates are retained. -/
theorem matrix_algebraic {ι : Type} {n r : ℕ} (U : Ultrafilter ι)
    (x : ι → Fin n → ℂ) (β : Fin r → ℂ) (M : ι → Fin n → Fin r → ℤ)
    (k : ι → Fin n → ℤ) (N : ℕ)
    (hy : ∀ a i, IsAlgebraic ℚ (Complex.exp (x a i)))
    (hβ : LinearIndependent (algebraicClosure ℚ ℂ) (Fin.cons (2 * Real.pi * Complex.I : ℂ) β))
    (hM : ∀ a i, (N : ℂ) * x a i =
      (∑ j, (M a i j : ℂ) * β j) + (k a i : ℂ) * (2 * Real.pi * Complex.I))
    (hx : ∀ i, IsAlgebraic (IntermediateField.adjoin ℂ
      (Set.range fun l => germHom U (fun a => Complex.exp (x a l))))
      (germHom U (fun a => x a i))) :
    ∀ i j, IsAlgebraic (IntermediateField.adjoin ℂ
      (Set.range fun l => germHom U (fun a => Complex.exp (x a l))))
      (germHom U (fun a => (M a i j : ℂ))) := by
  intro i j
  have hrow : ∀ a, (N : ℂ) * x a i =
      ∑ l : Fin (r + 1), (Fin.cons (2 * Real.pi * Complex.I : ℂ) β : Fin (r + 1) → ℂ) l *
        ((Fin.cons (k a i) (M a i) : Fin (r + 1) → ℤ) l : ℂ) := by
    intro a
    rw [hM, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [add_comm, mul_comm (k a i : ℂ)]
    congr 1
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h := isAlgebraic_exponent_germ U (fun a => x a i)
    (fun l a => Complex.exp (x a l))
    (Fin.cons (2 * Real.pi * Complex.I : ℂ) β)
    (fun a => Fin.cons (k a i) (M a i)) N
    (fun l a => hy a l) hβ hrow (hx i) j.succ
  simpa only [Fin.cons_succ] using h

end Q475
