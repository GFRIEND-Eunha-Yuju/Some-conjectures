import Mathlib
import Q472.FieldModel.Lists

/-!
A division-free integer characteristic polynomial. The executable definition
folds operations on coefficient lists over ordered indices and permutations.
The determinant expansion also handles the empty matrix.
-/

namespace Q472.FieldModel.Characteristic

open Polynomial

private theorem poly_sum {α : Type*} [DecidableEq α] (f : α → List ℤ)
    (l : List α) (hl : l.Nodup) :
    Lists.poly (l.foldr (fun i acc => Lists.add (f i) acc) []) =
      ∑ i ∈ l.toFinset, Lists.poly (f i) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    have hn : i ∉ l.toFinset := by simpa using hi
    simp only [List.foldr_cons, Lists.poly_add, List.toFinset_cons, Finset.sum_insert hn, ih ht]

private theorem poly_prod {α : Type*} [DecidableEq α] (f : α → List ℤ)
    (l : List α) (hl : l.Nodup) :
    Lists.poly (l.foldr (fun i acc => Lists.mul (f i) acc) [1]) =
      ∏ i ∈ l.toFinset, Lists.poly (f i) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    have hn : i ∉ l.toFinset := by simpa using hi
    simp only [List.foldr_cons, Lists.poly_mul, List.toFinset_cons, Finset.prod_insert hn, ih ht]

private def indices (ι : Type*) [Fintype ι] [LinearOrder ι] : List ι :=
  (Finset.univ : Finset ι).sort (· ≤ ·)

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private theorem indices_nodup : (indices ι).Nodup :=
  Finset.sort_nodup _ _

private theorem mem_indices (i : ι) : i ∈ indices ι := by
  simp [indices]

private def entry (A : Matrix ι ι ℤ) (i j : ι) : List ℤ :=
  Lists.sub (if i = j then [0, 1] else []) [A i j]

private theorem entry_spec (A : Matrix ι ι ℤ) (i j : ι) :
    Lists.poly (entry A i j) = A.charmatrix i j := by
  by_cases hij : i = j
  · subst j
    simp [entry, Lists.poly_sub]
  · simp [entry, hij, Lists.poly_sub, Matrix.charmatrix_apply_ne A i j hij]

private def term (A : Matrix ι ι ℤ) (σ : Equiv.Perm ι) : List ℤ :=
  Lists.mul [(Equiv.Perm.sign σ : ℤ)]
    ((indices ι).foldr (fun i acc => Lists.mul (entry A (σ i) i) acc) [1])

/-- Coefficients from constant to highest power, with possible trailing zeroes. -/
def characteristic (A : Matrix ι ι ℤ) : List ℤ :=
  (permsOfList (indices ι)).foldr (fun σ acc => Lists.add (term A σ) acc) []

theorem characteristic_spec (A : Matrix ι ι ℤ) :
    Lists.poly (characteristic A) = A.charpoly := by
  have hindices : (indices ι).toFinset = Finset.univ := by
    ext i
    simp [mem_indices]
  have hperms : (permsOfList (indices ι)).toFinset = Finset.univ := by
    ext σ
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact mem_permsOfList_of_mem (fun i _ => mem_indices i)
  change Lists.poly (characteristic A) = A.charmatrix.det
  rw [characteristic, poly_sum (term A) _ (nodup_permsOfList indices_nodup),
    hperms, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [term, Lists.poly_mul, poly_prod (fun i => entry A (σ i) i) _ indices_nodup, hindices]
  have hcast (z : ℤ) : (C z : ℤ[X]) = (z : ℤ[X]) := by
    simpa only [Int.cast_id] using map_intCast (C : ℤ →+* ℤ[X]) z
  simp only [Lists.poly_cons, Lists.poly_nil, mul_zero, add_zero, hcast, entry_spec]

end Q472.FieldModel.Characteristic
