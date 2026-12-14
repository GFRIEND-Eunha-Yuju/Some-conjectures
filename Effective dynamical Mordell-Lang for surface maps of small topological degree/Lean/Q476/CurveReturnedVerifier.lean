import Q476.CurveBivariateComplete
import Q476.GeomOrbitField

/-! A single enumerated test on all geometric return curves. Its only
arithmetic inputs are numerical bounds independent of the curve dynamics. -/

namespace Q476.CurveReturnedVerifier

open Q476.Algo Q476.CurveBranchSearch

variable {L : Type*} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] {d : ℕ}

def verifier (code : L → ℕ) (error : WeierstrassCurve L → ℕ)
    (height : CurveBivariate.Accurate code)
    (elliptic : CurveEllipticEscape.Accurate code error) : Verifier L d :=
  CurveUnified.verifier code error elliptic (CurveBivariate.verifier code height)

theorem complete (code : L → ℕ) (error : WeierstrassCurve L → ℕ)
    (height : CurveBivariate.Accurate code)
    (elliptic : CurveEllipticEscape.Accurate code error) :
    CompleteOnCurves (d := d) (verifier code error height elliptic) :=
  CurveUnified.complete code error elliptic _
    (CurveBivariate.complete code height GeomOrbitField.finite)

end Q476.CurveReturnedVerifier
