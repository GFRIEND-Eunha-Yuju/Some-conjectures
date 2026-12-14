import Q474.Arithmetic.LaurentFactors
import Q474.Decision.PowerCoordinates

namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section
variable {K : Type} [Field K]

def powerPolynomial (k r B : ℕ) (rows : List (List ℕ)) (terms : List (List K × K)) :
    AddMonoidAlgebra K (Fin k → ℤ) :=
  ∑ i : Fin terms.length, AddMonoidAlgebra.single
    (fun j : Fin k => ((rows.getD i.val []).getD j.val 0 : ℤ) - B)
    (Q474.Decision.horner 0 (terms.get i).1 * (terms.get i).2 ^ r)

theorem powerPolynomial_eq (k r B : ℕ) (rows : List (List ℕ)) (terms : List (List K × K)) :
    AddMonoidAlgebra.toMultiplicative K (Fin k → ℤ) (powerPolynomial k r B rows terms) =
      codedPower k r B rows terms := by
  unfold codedPower powerPolynomial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [rowWeight]

theorem effective_powerPolynomial :
    Can (ALL (K : Type) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (k r B : ℕ) (rows : List (List ℕ)) (terms : List (List K × K)),
        getE (powerPolynomial k r B rows terms)) := by
  eff_intro' K k r B rows terms
  eff_have : INPUT cs : List K, getE (Q474.Decision.horner 0 cs)
  · eff_intro cs
    eff_apply effective_horner K 0 cs <;> eff
  unfold powerPolynomial
  eff

end
end Q474.Arithmetic
