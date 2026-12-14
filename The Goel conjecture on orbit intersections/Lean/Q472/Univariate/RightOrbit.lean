import Q472.Univariate.State
import Q472.Univariate.Clear
import Q472.Univariate.Integral
import Q472.Univariate.Coordinates
import Q472.Univariate.Readout
import Q472.Univariate.Curve

/-! Whole-progression data from the integral matrix and the readout. -/

namespace Q472.Univariate.RightOrbit

variable {r : ℕ}

def values (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ) (n : ℕ) : Fin r → ℤ :=
  (A ^ n).mulVec y

def data (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (w : Fin r → ℚ) (d b : ℕ) :
    Curve.RayData (Fin r → ZMod (Clear.denominator w)) (Fin r → ℚ) where
  read := Residual.read w
  D := Clear.denominator w
  state := State.state (Clear.denominator w) (fun n => values A y (b + d * n))
  num := State.num (Clear.numerator w) (fun n => values A y (b + d * n))

theorem valid (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ)
    (w : Fin r → ℚ) (P : Fin r → Polynomial ℚ)
    (hw : ∀ t : ℚ, Residual.read w (Residual.eval P t) = t)
    (hinj : Function.Injective (values A y)) (d b : ℕ) (hd : 0 < d) :
    (data A y w d b).Valid (Integral.matrixQ A).mulVec (Integral.vectorQ y)
      b d (Residual.eval P) := by
  refine ⟨hw, ?_, ?_, ?_, State.hD _ (Clear.denominator_pos w), ?_, ?_⟩
  · apply Curve.infinite_of_injective _ _ _ _ hd
    intro i j hij
    change ((Integral.matrixQ A).mulVec)^[i] (Integral.vectorQ y) =
      ((Integral.matrixQ A).mulVec)^[j] (Integral.vectorQ y) at hij
    rw [Integral.iterate_matrixQ, Integral.iterate_matrixQ] at hij
    exact hinj (Integral.vectorQ_injective hij)
  · exact Coordinates.hpoly (Integral.matrixQ A) P w d (Readout.exists_positive_degree P w hw)
  · exact ⟨State.step (Clear.denominator w) (A ^ d),
      State.hstep (Clear.denominator w) (A ^ d) (fun k => values A y (b + d * k))
        (Clear.sample (values A y) A (Integral.pow_mulVec_succ A y) b d)⟩
  · intro n
    rw [Integral.iterate_matrixQ]
    exact State.hnum (Clear.denominator w) w (Clear.numerator w)
      (Clear.clear w) (fun k => values A y (b + d * k)) n
  · exact State.hmod (Clear.denominator w) (Clear.numerator w)
      (fun k => values A y (b + d * k))

end Q472.Univariate.RightOrbit
