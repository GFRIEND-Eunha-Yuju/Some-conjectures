import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.BigOperators.Ring.List

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective (decodePoly)
open MvPolynomial

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2200000

private def deleteStep (i j : ℕ) (s : List ℕ × List (List ℕ)) :=
  (j :: s.1, (if j = i then [s.1] else []) ++ s.2.map (j :: ·))

private def deletions (i : ℕ) (w : List ℕ) :=
  w.foldr (deleteStep i) ([], [])

def derivativeCode (i : ℕ) (p : Poly) : Poly :=
  p.flatMap fun t => (deletions i t.1).2.map fun w => (w, t.2)

open Primrec in
private theorem deletions_primrec : Primrec₂ deletions := by
  have hs : Primrec₂ (fun z : ℕ × List ℕ =>
      fun t : ℕ × (List ℕ × List (List ℕ)) => deleteStep z.1 t.1 t.2) := by
    refine .mk ?_
    unfold deleteStep
    exact (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd))).pair
      (list_append.comp (Primrec.ite (Primrec.eq.comp (fst.comp snd) (fst.comp fst))
        (list_cons.comp (fst.comp (snd.comp snd)) (const [])) (const []))
        ((snd.comp (snd.comp snd)).list_map
          (.mk (list_cons.comp (fst.comp (snd.comp fst)) snd))))
  exact .mk (list_foldr (h := fun z t => deleteStep z.1 t.1 t.2) snd (const ([], [])) hs)

open Primrec in
theorem derivativeCode_primrec : Primrec₂ derivativeCode := by
  have ht : Primrec₂ (fun z : ℕ × Poly => fun t : List ℕ × Coeff =>
      (deletions z.1 t.1).2.map fun w => (w, t.2)) := by
    exact .mk ((snd.comp (deletions_primrec.comp (fst.comp fst) (fst.comp snd))).list_map
      (.mk (snd.pair (snd.comp (snd.comp fst)))))
  exact .mk (snd.list_flatMap ht)

variable {K : Type} [Field K] {n : ℕ}

private noncomputable def letter (n : ℕ) (j : ℕ) : MvPolynomial (Fin n) K :=
  if h : j < n then X ⟨j, h⟩ else 0

private theorem letter_deriv (i : Fin n) (j : ℕ) :
    pderiv i (letter n j : MvPolynomial (Fin n) K) =
      if j = i.val then 1 else 0 := by
  by_cases h : j = i.val
  · subst j
    simp [letter, i.isLt]
  rw [if_neg h]
  unfold letter
  split
  · exact pderiv_X_of_ne (fun he => h (congrArg Fin.val he))
  · exact map_zero _

private theorem deletions_fst (i : ℕ) (w : List ℕ) : (deletions i w).1 = w := by
  induction w with
  | nil => rfl
  | cons j w ih => exact congrArg (List.cons j) ih

private theorem deletion_sum (i : Fin n) (w : List ℕ) :
    ((deletions i.val w).2.map fun v => (v.map (letter (K := K) n)).prod).sum =
      pderiv i (w.map (letter (K := K) n)).prod := by
  induction w with
  | nil => simp [deletions]
  | cons j w ih =>
    change (((if j = i.val then [(deletions i.val w).1] else []) ++
      (deletions i.val w).2.map (j :: ·)).map
        fun v => (v.map (letter (K := K) n)).prod).sum = _
    rw [deletions_fst, List.map_append, List.sum_append, List.map_map,
      List.map_cons, List.prod_cons, pderiv_mul, letter_deriv, ← ih, ← List.sum_map_mul_left]
    by_cases h : j = i.val <;> simp [h, List.map_map, Function.comp_def]

private theorem derivative_term (α : K) (i : Fin n) (w : List ℕ) (c : Coeff) :
    Poly.val ((deletions i.val w).2.map fun v => (v,c)) α n =
      pderiv i (Poly.val [(w,c)] α n) := by
  unfold Poly.val decodePoly
  rw [List.map_map, List.map_singleton, List.sum_singleton, pderiv_C_mul]
  change ((deletions i.val w).2.map fun v =>
    C (c.eval α) * (v.map (letter (K := K) n)).prod).sum =
    C (c.eval α) * pderiv i (w.map (letter (K := K) n)).prod
  rw [← deletion_sum, List.sum_map_mul_left]

theorem derivativeCode_val (α : K) (i : Fin n) (p : Poly) :
    (derivativeCode i.val p).val α n = pderiv i (p.val α n) := by
  induction p with
  | nil => simp [derivativeCode, Poly.val, decodePoly]
  | cons t p ih =>
    obtain ⟨w,c⟩ := t
    have hadd (a b : Poly) : Poly.val (a ++ b) α n = a.val α n + b.val α n := by
      simp [Poly.val, decodePoly]
    change Poly.val (((deletions i.val w).2.map fun v => (v,c)) ++
      derivativeCode i.val p) α n = pderiv i (Poly.val ([(w,c)] ++ p) α n)
    rw [hadd, hadd, map_add, derivative_term, ih]

#print axioms derivativeCode_primrec
#print axioms derivativeCode_val

end Q478.External
