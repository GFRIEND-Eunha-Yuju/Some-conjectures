import Q472.Univariate.EffectiveOps
import Q472.Univariate.Residual

/-!
Compile the rational readout, the polynomial curve and the coordinate
differences into exponential polynomials. The only orbit input is a
list expansion for each coordinate. The evaluation lemmas also cover
rank zero, empty coefficient lists and repeated bases.
-/

namespace Q472.Univariate.EffectiveSeries

variable {K : Type*} [Field K] {r : ℕ}

private theorem eval_flatten_ofFn (f : Fin r → List (Kˣ × List K)) (m : ℕ) :
    eval (List.ofFn f).flatten m = ∑ i, eval (f i) m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ, List.flatten_cons, eval_append, ih, Fin.sum_univ_succ]

def readSeries (w : Fin r → ℚ) (data : Fin r → List (Kˣ × List K)) :
    List (Kˣ × List K) :=
  (List.ofFn fun i => mul (const (w i : K)) (data i)).flatten

def residual (w : Fin r → ℚ) (P : Fin r → List ℚ)
    (data : Fin r → List (Kˣ × List K)) (j : Fin r) : List (Kˣ × List K) :=
  comp ((P j).map fun a : ℚ => (a : K)) (readSeries w data) ++
    mul (const (-1 : K)) (data j)

def fixedResidual (u : Fin r → ℚ) (data : Fin r → List (Kˣ × List K))
    (j : Fin r) : List (Kˣ × List K) :=
  const (u j : K) ++ mul (const (-1 : K)) (data j)

variable [CharZero K]

theorem evalPoly_ratCast (p : List ℚ) (t : ℚ) :
    evalPoly (p.map fun a : ℚ => (a : K)) (t : K) =
      (evalPoly (K := ℚ) p t : K) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons, evalPoly_cons, ih, evalPoly_cons, Rat.cast_add, Rat.cast_mul]

theorem eval_readSeries (w : Fin r → ℚ) (data : Fin r → List (Kˣ × List K))
    (Y : ℕ → Fin r → ℚ) (hdata : ∀ m j, eval (data j) m = (Y m j : K)) (m : ℕ) :
    eval (readSeries w data) m = (Residual.read w (Y m) : K) := by
  simp only [readSeries, eval_flatten_ofFn, eval_mul, eval_const, hdata]
  change (∑ i, Rat.castHom K (w i) * Rat.castHom K (Y m i)) =
    Rat.castHom K (∑ i, w i * Y m i)
  rw [map_sum]
  simp only [map_mul]

theorem eval_residual (w : Fin r → ℚ) (P : Fin r → List ℚ)
    (data : Fin r → List (Kˣ × List K)) (Y : ℕ → Fin r → ℚ)
    (hdata : ∀ m j, eval (data j) m = (Y m j : K)) (m : ℕ) (j : Fin r) :
    eval (residual w P data j) m =
      (evalPoly (K := ℚ) (P j) (Residual.read w (Y m)) : K) - (Y m j : K) := by
  rw [residual, eval_append, eval_comp, eval_readSeries w data Y hdata,
    evalPoly_ratCast, eval_mul, eval_const, hdata, neg_one_mul, sub_eq_add_neg]

omit [CharZero K] in
theorem eval_fixedResidual (u : Fin r → ℚ) (data : Fin r → List (Kˣ × List K))
    (Y : ℕ → Fin r → ℚ) (hdata : ∀ m j, eval (data j) m = (Y m j : K))
    (m : ℕ) (j : Fin r) :
    eval (fixedResidual u data j) m = (u j : K) - (Y m j : K) := by
  rw [fixedResidual, eval_append, eval_const, eval_mul, eval_const, hdata,
    neg_one_mul, sub_eq_add_neg]

end Q472.Univariate.EffectiveSeries
