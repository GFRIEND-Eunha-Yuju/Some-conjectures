import Q472.FieldModel.Lists
import Q472.Residual.Vector

/-!
Pack scalar polynomials into the coefficient vectors used by the residual
equation. The longest coordinate sets the number of columns. Missing entries
are zero, and an empty family gives an empty list.
-/

namespace Q472.FieldModel.VectorCode

variable {K : Type*} {d : ℕ}

private def width : List (List K) → ℕ
  | [] => 0
  | a :: t => max a.length (width t)

private theorem length_le_width {a : List K} {t : List (List K)} (h : a ∈ t) :
    a.length ≤ width t := by
  induction t with
  | nil => simp at h
  | cons b t ih =>
    rw [width]
    rcases List.mem_cons.mp h with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

variable [Field K]

private def columns : ℕ → (Fin d → List K) → List (Fin d → K)
  | 0, _ => []
  | m + 1, p => (fun i => (p i).headD 0) :: columns m (fun i => (p i).tail)

def pack (p : Fin d → List K) : List (Fin d → K) :=
  columns (width (List.ofFn p)) p

private theorem columns_eval (m : ℕ) (p : Fin d → List K) (n : ℕ) (l : Fin d)
    (h : (p l).length ≤ m) :
    Q472.Residual.Vector.eval (columns m p) (n : ℤ) l = Lists.eval (p l) (n : K) := by
  induction m generalizing p with
  | zero =>
    have hp : p l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [columns, Q472.Residual.Vector.eval, hp, Lists.eval]
  | succ m ih =>
    have ht : (p l).tail.length ≤ m := by
      rw [List.length_tail]
      omega
    rw [columns, Q472.Residual.Vector.eval, Pi.add_apply, Pi.smul_apply,
      ih (fun i => (p i).tail) ht, zsmul_eq_mul, Int.cast_natCast]
    cases p l <;> simp [Lists.eval]

theorem pack_eval (p : Fin d → List K) (n : ℕ) (l : Fin d) :
    Q472.Residual.Vector.eval (pack p) (n : ℤ) l =
      (Lists.poly (p l)).eval (n : K) := by
  rw [pack, ← Lists.eval_eq]
  exact columns_eval _ p n l (length_le_width (List.mem_ofFn.mpr ⟨l, rfl⟩))

end Q472.FieldModel.VectorCode
