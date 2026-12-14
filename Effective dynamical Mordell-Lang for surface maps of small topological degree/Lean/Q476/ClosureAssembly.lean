import Q476.Closure
import Q476.ClosureExceptional
import Q476.AlgoAccepted
import Q476.ClosureCut

/-! Assemble the verified finite search candidate and the computed components.
Only normalized chart agreement and forward stability are used on the surface. -/
namespace Q476.Algo.Instance

open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  {d : ℕ} (a : Instance K d) (p : Proposal K d)

def exceptionalOver : DNF (Fin d) (Closure.F K) :=
  geometricIntersection (algebraMap K (Closure.F K)) a.surface
    (a.cutFormula p)

def geometricBranches (N : ℕ) :=
  recoveredBranches (algebraMap K (Closure.F K)) a.surface
    (a.cutFormula p) N

def geometricCharts := a.charts.map (mapChart (algebraMap K (Closure.F K)))

def chartAgreement : Prop :=
  ∀ chart ∈ a.geometricCharts,
    ∀ x ∈ geometricSurface (algebraMap K (Closure.F K)) a.surface,
    ∀ h : chartValue chart x.val ≠ 0,
      projectiveStep a.geometricCharts x = some (decode ⟨chartValue chart x.val,h⟩)

def chartStability : Prop :=
  ∀ x ∈ geometricSurface (algebraMap K (Closure.F K)) a.surface, ∀ y,
    projectiveStep a.geometricCharts x = some y →
      y ∈ geometricSurface (algebraMap K (Closure.F K)) a.surface

variable (N : ℕ) (bound : HasCurveBound (a.exceptionalOver p) N)
  (agree : a.chartAgreement) (stable : a.chartStability)

def branchData :
    ComponentLoci (algebraMap K (Closure.F K)) a.charts p.step (a.geometricBranches p N) :=
  buildComponentLoci (algebraMap K (Closure.F K)) a.charts p.step (a.geometricBranches p N)
    (recoveredLoci (algebraMap K (Closure.F K)) a.charts a.surface
      (a.cutFormula p) N bound a.homogeneous agree stable)

theorem branchSurface :
    (a.branchData p N bound agree stable).surface =
      geometricSurface (algebraMap K (Closure.F K)) a.surface := rfl

theorem branchCertificates (hp : a.accept p = true) (start : DNF.Holds a.surface a.P.val) :
    (a.accepted p hp).input.Certificates p.step (a.branchData p N bound agree stable) := by
  apply a.accepted_certificates p hp (a.branchData p N bound agree stable)
  · rw [branchSurface, geometricSurface_iff]
    exact start
  · intro x y hx step
    rw [branchSurface] at hx ⊢
    apply stable _ hx
    simp only [geometricCharts, projectiveStep_map, step, Option.map_some]
  · intro x hx
    rwa [branchSurface, geometricSurface_iff] at hx
  · intro x hx he
    rw [branchSurface, geometricSurface_iff] at hx
    exact (recoveredBranches_iff (algebraMap K (Closure.F K)) a.surface
      (a.cutFormula p) N bound x).mpr ⟨hx,a.cut_covers p x.val he⟩

end Q476.Algo.Instance
