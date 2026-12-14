/-
The coefficient formulas are adapted from Mathlib's Affine.AddSubMap.
Copyright (c) 2026 Michael Stoll. Released under Apache 2.0.
-/
import Q476.AlgoEquations

/-! Executable factored expressions for the quadratic map and for the
degree-four recovery identities. The inverse discriminant is evaluated in
the field so the table is defined even before testing smoothness. -/

namespace Q476.CurveEllipticError

open Q476.Algo WeierstrassCurve

variable {K L : Type*} [Field K] [Field L]

private def square (a : K) (i : Fin 3) : PolyExpr (Fin 3) K :=
  .mul (.const a) (.pow (.var i) 2)

private def crossTerm (a : K) (i j : Fin 3) : PolyExpr (Fin 3) K :=
  .mul (.mul (.const a) (.var i)) (.var j)

def forward (W : WeierstrassCurve K) : Fin 3 → PolyExpr (Fin 3) K :=
  ![.add (.add (.add (square 1 0) (crossTerm (-W.b₄) 0 2))
      (crossTerm (-W.b₆) 1 2)) (square (-W.b₈) 2),
    .add (.add (.add (crossTerm 2 1 0) (crossTerm W.b₂ 0 2))
      (crossTerm W.b₄ 1 2)) (square W.b₆ 2),
    .add (square 1 1) (crossTerm (-4) 0 2)]

private def recoveryCoefficients (W : WeierstrassCurve K) :
    Fin 3 → Fin 3 → PolyExpr (Fin 3) K :=
  ![![PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (square (-W.b₂ ^ 2 * W.b₈ + 9 * W.b₂ * W.b₄ * W.b₆ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2) 0)
        (crossTerm (2 * W.b₂ * W.b₄ * W.b₈ - 2 * W.b₄ ^ 2 * W.b₆ - 10 * W.b₆ * W.b₈) 0 1))
        (crossTerm (-W.b₂ * W.b₆ * W.b₈ + W.b₄ * W.b₆ ^ 2) 0 2))
        (square (3 * W.b₄ ^ 2 * W.b₈ - 3 * W.b₄ * W.b₆ ^ 2) 1))
        (crossTerm (3 * W.b₄ * W.b₆ * W.b₈ - 3 * W.b₆ ^ 3) 1 2),
      PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (square (-W.b₂ * W.b₄ * W.b₈ + W.b₄ ^ 2 * W.b₆ + 5 * W.b₆ * W.b₈) 0)
        (crossTerm (2 * W.b₂ * W.b₆ * W.b₈ - 2 * W.b₄ * W.b₆ ^ 2 - 10 * W.b₈ ^ 2) 0 1))
        (crossTerm (-W.b₂ * W.b₈ ^ 2 + W.b₄ * W.b₆ * W.b₈) 0 2))
        (square (3 * W.b₄ * W.b₆ * W.b₈ - 3 * W.b₆ ^ 3) 1))
        (crossTerm (3 * W.b₄ * W.b₈ ^ 2 - 3 * W.b₆ ^ 2 * W.b₈) 1 2),
      PolyExpr.add (PolyExpr.add (square (W.b₂ * W.b₆ * W.b₈ - 8 * W.b₄ ^ 2 * W.b₈ + 7 * W.b₄ * W.b₆ ^ 2) 0)
        (crossTerm (-6 * W.b₄ * W.b₆ * W.b₈ + 6 * W.b₆ ^ 3) 0 1))
        (crossTerm (-8 * W.b₄ * W.b₈ ^ 2 + 8 * W.b₆ ^ 2 * W.b₈) 0 2)],
    ![PolyExpr.add (PolyExpr.add (crossTerm (96 * W.b₆) 0 1)
        (square (12 * W.b₂ * W.b₆ - 64 * W.b₈) 1))
        (crossTerm (16 * W.b₄ * W.b₆) 1 2),
      PolyExpr.add (PolyExpr.add (PolyExpr.add (square (-48 * W.b₆) 0)
        (crossTerm (32 * W.b₈) 0 1))
        (square (-4 * W.b₂ * W.b₈ + 16 * W.b₄ * W.b₆) 1))
        (crossTerm (16 * W.b₄ * W.b₈) 1 2),
      PolyExpr.add (PolyExpr.add (PolyExpr.add (PolyExpr.add (square (-12 * W.b₂ * W.b₆) 0)
        (crossTerm (8 * W.b₂ * W.b₈ - 32 * W.b₄ * W.b₆) 0 1))
        (crossTerm (-12 * W.b₆ ^ 2) 0 2))
        (square (-W.b₂ ^ 2 * W.b₈ + 9 * W.b₂ * W.b₄ * W.b₆ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2) 1))
        (crossTerm (4 * W.b₂ * W.b₄ * W.b₈ - 4 * W.b₂ * W.b₆ ^ 2) 1 2)],
    ![PolyExpr.add (PolyExpr.add (square (-12) 1)
        (crossTerm (-4 * W.b₂) 1 2))
        (square (W.b₂ ^ 2 - 32 * W.b₄) 2),
      PolyExpr.add (PolyExpr.add (PolyExpr.add (crossTerm (6) 0 1)
        (crossTerm (-W.b₂) 0 2))
        (crossTerm (-5 * W.b₄) 1 2))
        (square (W.b₂ * W.b₄ - 27 * W.b₆) 2),
      PolyExpr.add (PolyExpr.add (crossTerm (-8 * W.b₄) 0 2)
        (crossTerm (-12 * W.b₆) 1 2))
        (square (W.b₄ ^ 2 - 28 * W.b₈) 2)]]

def recovery (W : WeierstrassCurve K) (ij : Fin 3 × Fin 3) : PolyExpr (Fin 3) K :=
  .mul (.const W.Δ⁻¹) (recoveryCoefficients W ij.1 ij.2)

theorem forward_eq (W : WeierstrassCurve K) (f : K →+* L) (i : Fin 3) :
    (forward (W.map f) i).toMv = MvPolynomial.map f (addSubMap W i) := by
  fin_cases i <;> simp [forward, square, crossTerm, PolyExpr.toMv, addSubMap, sub_eq_add_neg,
    map_ofNat]

set_option maxHeartbeats 1400000 in
theorem recovery_eq (W : WeierstrassCurve K) [W.IsElliptic] (f : K →+* L)
    (ij : Fin 3 × Fin 3) :
    (recovery (W.map f) ij).toMv = MvPolynomial.map f
      (MvPolynomial.C (↑W.Δ'⁻¹ : K) * addSubMapCoeff W ij) := by
  fin_cases ij <;> simp [recovery, recoveryCoefficients, square, crossTerm, PolyExpr.toMv,
    addSubMapCoeff, Function.uncurry, Units.val_inv_eq_inv_val, map_ofNat]

end Q476.CurveEllipticError
