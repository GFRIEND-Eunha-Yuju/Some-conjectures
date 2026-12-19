import PatchTest

open OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.EffectiveVojta (Coeff Poly)
open MvPolynomial

namespace Q478.External

set_option maxHeartbeats 1800000

variable {F : Type} [Field F] {n : ℕ}

private def patchVar (x : Fin (n+1) → F) (j : ℕ) : F :=
  if h : j < n+1 then x ⟨j, h⟩ else 0

private theorem patchVar_zero (x : Fin (n+1) → F) : patchVar x 0 = x 0 := by
  simp [patchVar]

private theorem patchVar_succ (x : Fin (n+1) → F) (j : ℕ) :
    patchVar x (j+1) = (List.ofFn (fun i : Fin n => x i.succ))[j]?.getD 0 := by
  by_cases hj : j < n
  · rw [List.getElem?_eq_getElem (by simpa using hj)]
    simp [patchVar, hj]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)]
    simp [patchVar, hj]

variable [Algebra ℚ F]

private theorem patchWord_eval (x : Fin (n+1) → F) (w : List ℕ) :
    aeval x ((w.map fun j => if h : j < n+1 then
      X (⟨j,h⟩ : Fin (n+1)) else (0 : MvPolynomial (Fin (n+1)) ℚ)).prod) =
      (w.map (patchVar x)).prod := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih]
    by_cases hj : j < n+1 <;> simp [patchVar, hj]

private theorem patchCons_eval (x : Fin (n+1) → F) (w : List ℕ) (r : RatCode)
    (l : PolyCode RatCode) :
    aeval x (decodePoly decodeRat (n+1) ((w,r) :: l)) =
      (r.1 / (r.2 : F)) * (w.map (patchVar x)).prod +
      aeval x (decodePoly decodeRat (n+1) l) := by
  unfold decodePoly
  rw [List.map_cons, List.sum_cons, map_add, map_mul, aeval_C, patchWord_eval]
  simp [decodeRat, map_div₀]

private theorem patchShift_eval (x : Fin (n+1) → F) (l : PolyCode RatCode) :
    aeval x (decodePoly decodeRat (n+1) (l.map fun z => (0 :: z.1, z.2))) =
      x 0 * aeval x (decodePoly decodeRat (n+1) l) := by
  induction l with
  | nil => simp [decodePoly]
  | cons z l ih =>
    obtain ⟨w,r⟩ := z
    rw [List.map_cons, patchCons_eval, patchCons_eval, ih,
      List.map_cons, List.prod_cons, patchVar_zero]
    ring

theorem expandCoeff_eval (x : Fin (n+1) → F) (c : Coeff) :
    aeval x (decodePoly decodeRat (n+1) (expandCoeff c)) = c.eval (x 0) := by
  induction c with
  | nil => simp [expandCoeff, decodePoly, OAI.NumberTheory.EffectiveVojta.Coeff.eval]
  | cons r c ih =>
    change aeval x (decodePoly decodeRat (n+1)
      (([],r) :: (expandCoeff c).map fun z => (0 :: z.1, z.2))) =
      r.1 / (r.2 : F) + x 0 * OAI.NumberTheory.EffectiveVojta.Coeff.eval c (x 0)
    rw [patchCons_eval, patchShift_eval, ih, List.map_nil, List.prod_nil, mul_one]

private theorem patchAppend_eval (x : Fin (n+1) → F) (l : PolyCode RatCode)
    (w : List ℕ) (tail : PolyCode RatCode) :
    aeval x (decodePoly decodeRat (n+1)
      ((l.map fun z => (z.1 ++ w, z.2)) ++ tail)) =
      aeval x (decodePoly decodeRat (n+1) l) * (w.map (patchVar x)).prod +
      aeval x (decodePoly decodeRat (n+1) tail) := by
  induction l with
  | nil => simp [decodePoly]
  | cons z l ih =>
    obtain ⟨u,r⟩ := z
    rw [List.map_cons, List.cons_append, patchCons_eval, patchCons_eval, ih,
      List.map_append, List.prod_append]
    ring

theorem expandPoly_eval (x : Fin (n+1) → F) (p : Poly) :
    aeval x (decodePoly decodeRat (n+1) (expandPoly n p)) =
      p.eval (x 0) (List.ofFn (fun i : Fin n => x i.succ)) := by
  induction p with
  | nil => simp [expandPoly, decodePoly, OAI.NumberTheory.EffectiveVojta.Poly.eval]
  | cons t p ih =>
    have h : expandPoly n (t :: p) =
        ((expandCoeff t.2).map fun z => (z.1 ++ t.1.map Nat.succ, z.2)) ++
        expandPoly n p := by simp only [expandPoly, List.flatMap_cons]
    rw [h, patchAppend_eval, expandCoeff_eval, ih]
    simp only [List.map_map, Function.comp_def, patchVar_succ,
      OAI.NumberTheory.EffectiveVojta.Poly.eval, List.map_cons, List.sum_cons]

#print axioms expandCoeff_eval
#print axioms expandPoly_eval

end Q478.External
