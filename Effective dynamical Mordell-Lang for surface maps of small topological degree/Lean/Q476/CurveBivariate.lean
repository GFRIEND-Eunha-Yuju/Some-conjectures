import Q476.CurveGenericAssemble

/-! A certificate on one actual coordinate. The two polynomials are kept as
rectangular coefficient tables, with the powers left unexpanded. -/

namespace Q476.CurveBivariate

open Q476.Algo Q476.CurveRelationCheck

universe u

variable {L : Type u} [Field L] {D N d : ℕ} {ι : Type}

abbrev Table (L : Type*) (D N : ℕ) := Fin D × Fin (N+1) → L

def read (D N : ℕ) (a : List (List L)) : Table L D N :=
  fun ij => (((a[ij.1.val]?).getD [])[ij.2.val]?).getD 0

def write (a : Table L D N) : List (List L) :=
  List.ofFn fun i => List.ofFn fun j => a (i,j)

theorem read_write (a : Table L D N) : read D N (write a) = a := by
  have get {α : Type u} {m : ℕ} (f : Fin m → α) (i : Fin m) (z : α) :
      ((List.ofFn f)[i.val]?).getD z = f i := by
    simp [i.isLt]
  funext ij
  unfold read write
  rw [get, get]

def eval (a : Table L D N) (x y : L) : L :=
  ∑ ij, a ij * (x ^ ij.1.val * y ^ ij.2.val)

def Valid (p q : Table L D N) (x y : L) : Prop :=
  eval q x y ≠ 0 ∧ x ^ (4*N) * eval q x y = eval p x y

private def sumList : List (PolyExpr ι L) → PolyExpr ι L
  | [] => .const 0
  | p :: ps => .add p (sumList ps)

private theorem sumList_value (ps : List (PolyExpr ι L)) (z : ι → L) :
    (sumList ps).value z = (ps.map fun p => p.value z).sum := by
  induction ps <;> simp [sumList, PolyExpr.value, *]

private def sumFin {n : ℕ} (f : Fin n → PolyExpr ι L) : PolyExpr ι L :=
  sumList (List.ofFn f)

private theorem sumFin_value {n : ℕ} (f : Fin n → PolyExpr ι L) (z : ι → L) :
    (sumFin f).value z = ∑ i, (f i).value z := by
  simp [sumFin, sumList_value, List.map_ofFn, Function.comp_def, List.sum_ofFn]

def expr (a : Table L D N) (s t : ι) : PolyExpr ι L :=
  sumFin fun i : Fin D => sumFin fun j : Fin (N+1) =>
    .mul (.const (a (i,j))) (.mul (.pow (.var s) i.val) (.pow (.var t) j.val))

theorem expr_value (a : Table L D N) (s t : ι) (z : ι → L) :
    (expr a s t).value z = eval a (z s) (z t) := by
  simp only [expr, sumFin_value, PolyExpr.value, eval, Fintype.sum_prod_type]

def formula (p q : Table L D N) (s t : ι) : DNF ι L :=
  [⟨[.add (.mul (.pow (.var s) (4*N)) (expr q s t))
    (.mul (.const (-1)) (expr p s t))], [expr q s t]⟩]

theorem formula_iff (p q : Table L D N) (s t : ι) (z : ι → L) :
    DNF.Holds (formula p q s t) z ↔ Valid p q (z s) (z t) := by
  simp [formula, DNF.Holds, Clause.Holds, PolyExpr.value, expr_value, Valid,
    ← sub_eq_add_neg, sub_eq_zero, and_comm]

def listedValues (S : List L) (s : ι) : DNF ι L :=
  S.map fun c => ⟨[.add (.var s) (.const (-c))], []⟩

theorem listedValues_iff (S : List L) (s : ι) (z : ι → L) :
    DNF.Holds (listedValues S s) z ↔ z s ∈ S := by
  simp [listedValues, DNF.Holds, Clause.Holds, PolyExpr.value,
    ← sub_eq_add_neg, sub_eq_zero]

end Q476.CurveBivariate
