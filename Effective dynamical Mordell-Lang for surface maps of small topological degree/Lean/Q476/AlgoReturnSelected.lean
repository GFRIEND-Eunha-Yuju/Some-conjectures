import Q476.AlgoReturnGeometry
import Q476.AlgoVerified
import Q476.ClosureInput

namespace Q476.Algo

open CurveBranchSearch
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K L : Type*} [Field K] [Field L] {d : ℕ}

theorem target_closed (φ : K →+* L) (target : List (PolyExpr (Fin d) K))
    (hom : ∀ q ∈ target, ∃ n, q.toMv.IsHomogeneous n) :
    IsClosed {p : NormalPoint L d | DNF.Holds (equations φ target) p.val} := by
  have eq : {p : NormalPoint L d | DNF.Holds (equations φ target) p.val} =
      ⋂ q ∈ target, {p : NormalPoint L d |
        MvPolynomial.eval p.val (q.mapCoeffs φ).toMv = 0} := by
    ext p
    simp [equations, DNF.Holds, Clause.Holds, PolyExpr.value_eq_eval]
  rw [eq]
  apply isClosed_iInter
  intro q
  apply isClosed_iInter
  intro hq
  obtain ⟨n, hn⟩ := hom q hq
  rw [PolyExpr.toMv_mapCoeffs]
  exact isClosed_homogeneous_zero (hn.map φ)

variable [DecidableEq L] [CharZero L] [Encodable L] [IsAlgClosed L]

def CompleteOnCurves (v : Verifier L d) : Prop :=
  ∀ C H charts j r S, ReturnGeometry C H charts j r S → v.Complete charts j r C H

namespace Instance

variable [NumberField K] [DecidableEq K] [Encodable K]
  (a : Instance K d) (p : Proposal K d)

theorem complete_of_curves (geom : a.GeometricInput) (agree : a.chartAgreement)
    (stable : a.chartStability) (hp : a.accept p = true)
    (N : ℕ) (bound : HasCurveBound (a.exceptionalOver p) N)
    (cone : ∀ c, ∃ J : Ideal (MvPolynomial (Fin d) (Closure.F K)), J.IsPrime ∧
      J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) (Closure.F K)) ∧
      Algebra.trdeg (Closure.F K) (MvPolynomial (Fin d) (Closure.F K) ⧸ J) = 2 ∧
      ∀ x : NormalPoint (Closure.F K) d,
        DNF.Holds (a.geometricBranches p N c) x.val ↔
          x.val ∈ MvPolynomial.zeroLocus (Closure.F K) J)
    (v : Verifier (Closure.F K) d) (complete : CompleteOnCurves v) :
    a.CompleteOnBranches v p N := by
  intro c j hj periodic r hr
  have pos := ((a.accept_iff p).mp hp).1
  let g := recoveredLoci (algebraMap K (Closure.F K)) a.charts a.surface
    (a.cutFormula p) N bound a.homogeneous agree stable
  obtain ⟨into, distinct⟩ :=
    (dominantReturn_iff (@polynomialDecision (Closure.F K) _ _ _ _ _)
      (@polynomialDecision_iff (Closure.F K) _ _ _ _ _) a.geometricCharts
      (p.step*j) (a.geometricBranches p N c)).mp periodic
  exact complete _ _ _ _ _ g.surface
    ⟨Nat.mul_pos pos hj, Nat.mul_lt_mul_of_pos_left hr pos, g.closed c, g.irreducible c,
      g.dim c, target_closed _ _ geom.target, g.inside c, g.homogeneous, g.agree,
      g.stable, into, distinct, cone c⟩

end Instance
end Q476.Algo
