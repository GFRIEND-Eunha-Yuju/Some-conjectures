import Q476.CurveReturnedVerifier
import Q476.CurveEllipticError
import Q476.AlgoAbsolute

/-! The return-curve verifier with its arithmetic instantiated. -/

namespace Q476.CurveTotal

open Q476.Algo Q476.CurveBranchSearch

variable {L : Type*} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] {d : ℕ}

def verifier : Verifier L d :=
  CurveReturnedVerifier.verifier Absolute.code (CurveEllipticError.error Absolute.code)
    Absolute.accurate (CurveEllipticError.accurate Absolute.code Absolute.accurate)

theorem complete : CompleteOnCurves (L := L) (d := d) verifier :=
  CurveReturnedVerifier.complete Absolute.code (CurveEllipticError.error Absolute.code)
    Absolute.accurate (CurveEllipticError.accurate Absolute.code Absolute.accurate)

end Q476.CurveTotal
