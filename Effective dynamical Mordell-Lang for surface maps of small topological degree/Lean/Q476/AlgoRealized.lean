import Q476.AlgoGeometric
import Q476.CurveRealization

/-! The periodic branch uses the normalization and a classified curve model.
The solver receives no list of hitting times, even on finite targets. -/

namespace Q476.Algo.ProjectiveInput

universe u v w

variable {K : Type u} [Field K] [NumberField K] [DecidableEq K] {d s : ℕ}
  {Y : Type*} [TopologicalSpace Y]

/-- Models are needed only for a component that contains the current point
and has passed the periodicity test at a positive gap. -/
structure Models (a : ProjectiveInput K d)
    (legal : OrbitDefined (projectiveStep a.charts) a.P)
    (k : ℕ) (t : BranchTests (NormalPoint K d) s) where
  present : ∀ r : Fin k, ∀ i j, 0 < j → ∀ c, t.membership c (a.suborbit legal k r.val i) = true →
    t.positivePeriodic c j = true →
    CurveRealization.Presentation.{u,v,w} (a.suborbit legal k r.val)
      (hit a.atlas.coords a.atlas.target) i j

variable {a : ProjectiveInput K d} {legal : OrbitDefined (projectiveStep a.charts) a.P}
  {k : ℕ} {t : BranchTests (NormalPoint K d) s}

def Models.returns (models : Models a legal k t) (r : Fin k) :
    ReturnTests (a.suborbit legal k r.val) (hit a.atlas.coords a.atlas.target) :=
  t.returns _ _ fun i j hj c hm hc => (models.present r i j hj c hm hc).toData

theorem Models.verified (models : Models a legal k t) (geo : BranchGeometry t Y)
    (geometry : a.Graphs k t geo) (r : Fin k) :
    a.atlas.Estimates (models.returns r) :=
  a.estimates legal k r.val t geo geometry (models.returns r) rfl

/-- Launch each residue search and combine the resulting finite lists. -/
def Models.solve (models : Models a legal k t)
    (bounds : ∀ r : Fin k, a.atlas.Estimates (models.returns r)) :
    List (ℕ × ℕ) :=
  a.atlas.solve legal k models.returns bounds

theorem Models.solve_correct (models : Models a legal k t)
    (geo : BranchGeometry t Y) (geometry : a.Graphs k t geo) (hk : 0 < k)
    (f : NormalPoint K d → Option (NormalPoint K d)) (defined : OrbitDefined f a.P)
    (atlas : AtlasOnOrbit a.atlas.coords a.atlas.decode a.charts f a.P)
    (equations : List (MvPolynomial (Fin d) K)) (eqs : a.target.map PolyExpr.toMv = equations)
    (n : ℕ) :
    Covers (models.solve (models.verified geo geometry)) n ↔
      ∃ Q, partialIterate f n a.P = some Q ∧ ∀ p ∈ equations, MvPolynomial.eval Q.val p = 0 :=
  a.atlas.solve_correct_for_map f defined atlas k models.returns
    (models.verified geo geometry) hk equations eqs n

end Q476.Algo.ProjectiveInput
