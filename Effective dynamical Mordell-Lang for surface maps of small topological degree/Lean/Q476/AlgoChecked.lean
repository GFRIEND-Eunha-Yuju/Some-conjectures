import Q476.AlgoRealized

/-! A checked return procedure can work directly on the original
projective points. Normalized models are one way to provide it. -/
namespace Q476.Algo.ProjectiveInput

universe u v

variable {K : Type u} [Field K] [NumberField K] [DecidableEq K] {d s : ℕ}
  {Y : Type*} [TopologicalSpace Y]

structure Checked (a : ProjectiveInput K d)
    (legal : OrbitDefined (projectiveStep a.charts) a.P)
    (k : ℕ) (t : BranchTests (NormalPoint K d) s) where
  returns : ∀ r : Fin k, ReturnTests.{u,v} (a.suborbit legal k r.val)
    (hit a.atlas.coords a.atlas.target)
  check : ∀ r, (returns r).check = t.hitPeriodic (a.suborbit legal k r.val)

variable {a : ProjectiveInput K d} {legal : OrbitDefined (projectiveStep a.charts) a.P}
  {k : ℕ} {t : BranchTests (NormalPoint K d) s}

def Models.checked (models : Models a legal k t) : Checked a legal k t :=
  ⟨models.returns, fun _ => rfl⟩

def Checked.answer (checked : Checked a legal k t)
    (geo : BranchGeometry t Y) (geometry : a.Graphs k t geo) (hk : 0 < k)
    (f : NormalPoint K d → Option (NormalPoint K d)) (defined : OrbitDefined f a.P)
    (atlas : AtlasOnOrbit a.atlas.coords a.atlas.decode a.charts f a.P) :
    {answer : List (ℕ × ℕ) // ∀ n, Covers answer n ↔
      ∃ Q, partialIterate f n a.P = some Q ∧
        ∀ p ∈ a.target.map PolyExpr.toMv, MvPolynomial.eval Q.val p = 0} := by
  have bounds : ∀ r, a.atlas.Estimates (checked.returns r) :=
    fun r => a.estimates legal k r.val t geo geometry (checked.returns r) (checked.check r)
  exact ⟨a.atlas.solve legal k checked.returns bounds, fun n =>
    a.atlas.solve_correct_for_map f defined atlas k checked.returns bounds hk
      (a.target.map PolyExpr.toMv) rfl n⟩

end Q476.Algo.ProjectiveInput
