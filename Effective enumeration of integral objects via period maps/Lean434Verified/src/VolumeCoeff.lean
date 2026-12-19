import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations
import OAI.NumberTheory.Transcendence.Eff.External
import OAI.NumberTheory.Transcendence.Effective.StandardCode
import OAI.NumberTheory.Transcendence.Eff.Polynomial

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective
open Polynomial

namespace Q478.External

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000

noncomputable def coeffMul (a b : Coeff) : Coeff :=
  let p := decodeCoeff a * decodeCoeff b
  (List.range (p.natDegree + 1)).map (fun i => encodeRat (p.coeff i))

theorem coeffMul_computable : Computable₂ coeffMul := by
  unfold Computable₂
  apply eff_iff_computable.mp
  unfold coeffMul
  eff

private theorem decoded_coeff (l : Coeff) (i : ℕ) :
    (decodeCoeff l).coeff i = (l[i]?.map decodeRat).getD 0 := by
  induction l generalizing i with
  | nil => simp [decodeCoeff]
  | cons r l ih =>
    change (C (decodeRat r) + X * decodeCoeff l).coeff i = _
    cases i with
    | zero => simp
    | succ i => simp [coeff_X_mul, ih]

theorem coeffMul_val (a b : Coeff) : (coeffMul a b).val = a.val * b.val := by
  change decodeCoeff (coeffMul a b) = decodeCoeff a * decodeCoeff b
  ext i
  rw [decoded_coeff]
  let p := decodeCoeff a * decodeCoeff b
  change (((List.range (p.natDegree + 1)).map (fun j => encodeRat (p.coeff j)))[i]?.map
    decodeRat).getD 0 = p.coeff i
  by_cases h : i < p.natDegree + 1
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp
  · have hz : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
    simp [hz]

theorem coeffMul_eval {K : Type} [Field K] [CharZero K] (a b : Coeff) (α : K) :
    (coeffMul a b).eval α = a.eval α * b.eval α := by
  rw [Coeff.eval_eq, coeffMul_val, map_mul, Coeff.eval_eq, Coeff.eval_eq]

#print axioms coeffMul_computable
#print axioms coeffMul_eval

end Q478.External
