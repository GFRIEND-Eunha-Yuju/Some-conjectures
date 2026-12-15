import Q478.ArithBoundDenom
import OAI.NumberTheory.Transcendence.Eff.Basic
import OAI.NumberTheory.Transcendence.Eff.External
import OAI.NumberTheory.Transcendence.Effective.StandardCode
import OAI.NumberTheory.Transcendence.Eff.AlgOps

namespace Q478.External

open OAI.NumberTheory.Transcendence.Effective

theorem codeDenominator_computable : Computable Q478.Arith.codeDenominator := by
  have eq : Q478.Arith.codeDenominator = fun l : List (ℤ × ℕ) =>
      l.foldr (fun a d => (if 1 ≤ a.2 then a.2 else 1) * d) 1 := by
    funext l
    induction l with
    | nil => rfl
    | cons a l ih =>
      change max 1 a.2 * Q478.Arith.codeDenominator l = _
      rw [ih, List.foldr_cons, max_def]
  rw [eq]
  apply eff_iff_computable.mp
  eff

#print axioms codeDenominator_computable

end Q478.External
