import Q472.Residual.Clear

/-!
Affine substitution for the polynomial equations left on a progression.
Coefficients are in ascending order. An empty list represents zero, and
trailing zero coefficients are allowed throughout.
-/

namespace Q472.Residual.Affine

def add : List ℚ → List ℚ → List ℚ
  | [], q => q
  | x :: p, [] => x :: p
  | x :: p, y :: q => (x + y) :: add p q

theorem eval_add (p q : List ℚ) (t : ℤ) :
    Clear.eval (add p q) t = Clear.eval p t + Clear.eval q t := by
  induction p generalizing q with
  | nil => simp [add, Clear.eval]
  | cons x p ih =>
    cases q with
    | nil => simp [add, Clear.eval]
    | cons y q =>
      simp only [add, Clear.eval, ih]
      ring

def scale (u : ℚ) (p : List ℚ) : List ℚ :=
  p.map fun x => u * x

theorem eval_scale (u : ℚ) (p : List ℚ) (t : ℤ) :
    Clear.eval (scale u p) t = u * Clear.eval p t := by
  unfold scale
  induction p with
  | nil => simp [Clear.eval]
  | cons x p ih =>
    simp only [List.map_cons, Clear.eval, ih]
    ring

/-- In each Horner step, compute the substituted tail once and use it for
both the constant and linear parts of the affine multiplier. -/
def substitute (a b : ℤ) : List ℚ → List ℚ
  | [] => []
  | x :: p =>
    let tail := substitute a b p
    add (scale (a : ℚ) tail) (x :: scale (b : ℚ) tail)

theorem eval_substitute (a b : ℤ) (p : List ℚ) (t : ℤ) :
    Clear.eval (substitute a b p) t = Clear.eval p (a + b * t) := by
  induction p with
  | nil => simp [substitute, Clear.eval]
  | cons x p ih =>
    simp only [substitute, eval_add, Clear.eval, eval_scale, ih, Int.cast_add, Int.cast_mul]
    ring

def difference (p q : List ℚ) (a b c d : ℤ) : List ℚ :=
  add (substitute a b p) (scale (-1) (substitute c d q))

theorem difference_iff (p q : List ℚ) (a b c d t : ℤ) :
    Clear.eval (difference p q a b c d) t = 0 ↔
      Clear.eval p (a + b * t) = Clear.eval q (c + d * t) := by
  rw [difference, eval_add, eval_scale, eval_substitute, eval_substitute,
    neg_one_mul, ← sub_eq_add_neg, sub_eq_zero]

end Q472.Residual.Affine
