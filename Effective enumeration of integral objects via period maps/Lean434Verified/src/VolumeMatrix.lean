import VolumeDetDefs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective (decodePoly)

namespace Q478.External

set_option maxHeartbeats 2400000

private abbrev DetNode := Poly × List (List Poly)

private def rowsOf {d : ℕ} (a : Matrix (Fin d) (Fin d) Poly) :=
  List.ofFn fun i => List.ofFn (a i)

private theorem erase_column {d : ℕ} (v : Fin (d+1) → Poly) (j : Fin (d+1)) :
    (List.ofFn v).eraseIdx j.val = List.ofFn (fun k => v (j.succAbove k)) := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx, j.isLt]
  intro k hk hl
  have hk' : k < d := by simpa using hl
  rw [List.getElem_eraseIdx]
  split <;> simp only [List.getElem_ofFn] <;> apply congrArg v
  · rename_i h
    exact (Fin.succAbove_of_castSucc_lt j ⟨k, hk'⟩ h).symm
  · rename_i h
    exact (Fin.succAbove_of_le_castSucc j ⟨k, hk'⟩ (Nat.le_of_not_gt h)).symm

private theorem detBranch_rows {d : ℕ} (w : Poly) (a : Matrix (Fin (d+1)) (Fin (d+1)) Poly) :
    detBranch (w, rowsOf a) = List.ofFn (fun j : Fin (d+1) =>
      (polyMul w (polyMul (detSign j.val) (a 0 j)),
        rowsOf (a.submatrix Fin.succ j.succAbove))) := by
  unfold detBranch rowsOf
  simp only [List.length_ofFn]
  apply List.ext_getElem
  · simp
  intro j hj hj'
  have hj0 : j < d+1 := by simpa using hj'
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.ofFn_succ (f := fun i => List.ofFn (a i))]
  simp only [List.getElem?_cons_zero, Option.getD_some, List.tail_cons, List.map_ofFn]
  rw [List.getElem?_eq_getElem (by simpa using hj0), List.getElem_ofFn]
  apply Prod.ext
  · rfl
  · apply congrArg (List.ofFn (n := d))
    funext k
    exact erase_column (a k.succ) ⟨j, hj0⟩

variable {K : Type} [Field K] [CharZero K]

private theorem sign_val (α : K) (n j : ℕ) :
    (detSign j).val α n = (-1 : MvPolynomial (Fin n) K) ^ j := by
  have hpow : (-1 : MvPolynomial (Fin n) K) ^ j = (-1) ^ (j % 2) := by
    conv => lhs; rhs; rw [← Nat.mod_add_div j 2]
    rw [pow_add, pow_mul]
    simp
  rw [hpow]
  have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hj with hj | hj <;> simp [detSign, hj, Poly.val, decodePoly, Coeff.eval]

private noncomputable def expandVal (α : K) (n d : ℕ) (xs : List DetNode) :=
  Poly.val (((detExpand^[d]) xs).flatMap Prod.fst) α n

private theorem expand_append (α : K) (n d : ℕ) (xs ys : List DetNode) :
    expandVal α n d (xs ++ ys) = expandVal α n d xs + expandVal α n d ys := by
  have h : (detExpand^[d]) (xs ++ ys) = (detExpand^[d]) xs ++ (detExpand^[d]) ys := by
    induction d with
    | zero => rfl
    | succ d ih =>
      simp only [Function.iterate_succ_apply', ih]
      exact List.flatMap_append
  simp only [expandVal, h, List.flatMap_append, Poly.val, decodePoly, List.map_append,
    List.sum_append]

private theorem expand_ofFn (α : K) (n d r : ℕ) (f : Fin r → DetNode) :
    expandVal α n d (List.ofFn f) = ∑ j, expandVal α n d [f j] := by
  have h (l : List DetNode) :
      expandVal α n d l = (l.map (fun x => expandVal α n d [x])).sum := by
    induction l with
    | nil =>
      have hempty : (detExpand^[d]) [] = [] := Function.iterate_fixed (f := detExpand) rfl d
      simp [expandVal, hempty, Poly.val, decodePoly]
    | cons x xs ih =>
      rw [← List.singleton_append, expand_append, ih]
      simp
  rw [h, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem expand_singleton (α : K) (n d : ℕ) (w : Poly)
    (a : Matrix (Fin d) (Fin d) Poly) :
    expandVal α n d [(w, rowsOf a)] = w.val α n * (a.map (fun p => p.val α n)).det := by
  induction d generalizing w with
  | zero => simp [expandVal, Matrix.det_isEmpty]
  | succ d ih =>
    have hstep (x : DetNode) : expandVal α n (d+1) [x] = expandVal α n d (detBranch x) := by
      simp [expandVal, Function.iterate_succ_apply, detExpand]
    rw [hstep, detBranch_rows, expand_ofFn, Matrix.det_succ_row_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, polyMul_val, polyMul_val, sign_val, mul_assoc]
    rfl

theorem detCode_val (α : K) (n d : ℕ) (a : Matrix (Fin d) (Fin d) Poly) :
    (detCode d (List.ofFn (fun i => List.ofFn (a i)))).val α n =
      (a.map (fun p => p.val α n)).det := by
  change expandVal α n d [(detSign 0, rowsOf a)] = _
  rw [expand_singleton, sign_val, pow_zero, one_mul]

end Q478.External
