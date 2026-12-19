import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations
import Mathlib.Algebra.BigOperators.Fin

open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

def literalMonomial (l : List ℕ) : Poly := [(l, [(1, 1)])]

theorem literalMonomial_primrec : Primrec literalMonomial :=
  Primrec.list_cons.comp (Primrec.id.pair (Primrec.const [(1, 1)])) (Primrec.const [])

theorem literalMonomial_eval {n d : ℕ} (a : Fin d → Fin n)
    {F : Type} [Field F] (β : F) (u : Fin n → F) :
    (literalMonomial (List.ofFn (fun j => (a j).val))).eval β (List.ofFn u) =
      ∏ j : Fin d, u (a j) := by
  simp [literalMonomial, Poly.eval, Coeff.eval, List.map_ofFn, Function.comp_def,
    List.getElem?_ofFn, Fin.prod_ofFn]

#print axioms literalMonomial_primrec
#print axioms literalMonomial_eval

end Q478.External
