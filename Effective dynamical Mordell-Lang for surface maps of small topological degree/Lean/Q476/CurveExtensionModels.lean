import Q476.AlgoRealized
import Q476.CurveReachable

/-! Extension data may be chosen after a periodic component is found.
Only projections of the actual forward orbit are transferred back to the
base field. The transfer is computed by the first occurrence algorithm. -/

namespace Q476.Algo.ProjectiveInput

universe u v w z

variable {K : Type u} [Field K] [NumberField K] [DecidableEq K] {d s : ℕ}
  {a : ProjectiveInput K d} {legal : OrbitDefined (projectiveStep a.charts) a.P}
  {k : ℕ} {t : BranchTests (NormalPoint K d) s}

structure ExtensionPresentation (x : ℕ → NormalPoint K d)
    (target : NormalPoint K d → Bool) (i j : ℕ) where
  Point : Type z
  embed : NormalPoint K d ↪ Point
  test : Point → Bool
  compatible : ∀ P, test (embed P) = target P
  data : CurveRealization.Presentation.{z,v,w} (fun n => embed (x n)) test i j

def Models.ofExtension
    (present : ∀ r : Fin k, ∀ i j, 0 < j → ∀ c,
      t.membership c (a.suborbit legal k r.val i) = true →
      t.positivePeriodic c j = true →
      ExtensionPresentation.{u,v,w,z} (a.suborbit legal k r.val)
        (hit a.atlas.coords a.atlas.target) i j) :
    Models.{u,v,w} a legal k t where
  present r i j hj c member periodic := by
    let extension := present r i j hj c member periodic
    exact CurveReachable.presentation extension.data extension.embed (fun _ => rfl)
      extension.compatible (partialIterate (projectiveStep a.charts) k)
      (fun n => orbitPoint_residue_next _ _ legal k r.val n)

end Q476.Algo.ProjectiveInput
