import Q476.GenericLimit
import Q476.AlgoConditionalMain

namespace Q476.Algo.LocalCharts
open MvPolynomial
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : ℕ}
    (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)
    [prime : (geometricIdeal E).IsPrime]

/-- The only numerical promise concerns the root limit of the mixed
hyperplane degrees and the degree of the function field extension. -/
def RawDegreeGap : Prop :=
  ∀ j : Fin d, IsLeast {i : Fin d | ∃ z : NormalPoint (Closure.F K) d,
      z.val ∈ zeroLocus (Closure.F K) (geometricIdeal E) ∧ z.val i ≠ 0} j →
    ∀ φ : GeomGenericCone.E (geometricIdeal E) j →ₐ[Closure.F K]
        GeomGenericCone.E (geometricIdeal E) j,
      ActsOnChart (geometricIdeal E) j φ (mapChart (algebraMap K (Closure.F K)) F) →
        DegreeGap (Submodule.span (Closure.F K)
          (Set.range (GeomGenericCone.f (geometricIdeal E) j))) φ

set_option maxHeartbeats 800000 in
theorem dynamics_of_gap (h : InputValid E F) (table : Growth.RationalTable K)
    (P : NormalPoint K d) (target : List (PolyExpr (Fin d) K))
    (selfMap : PreservesSurface E F)
    (dimension : Algebra.trdeg (Closure.F K)
      (MvPolynomial (Fin d) (Closure.F K) ⧸ geometricIdeal E) = 3)
    (target_homogeneous : ∀ q ∈ target, ∃ m, q.toMv.IsHomogeneous m)
    (dominant : Dominant E F) (gap : RawDegreeGap E F) :
    Nonempty (rationalInstance E F h table P target).Dynamics := by
  let a := rationalInstance E F h table P target
  have geom := rationalInstance_geometricInput E F h table P target selfMap prime dimension
    target_homogeneous
  have agree := rationalInstance_agreement E F h table P target
  have stable := rationalInstance_stability E F h table P target selfMap
  have dom := dominant_on_atlas E F h table P target dominant
  have hom := geometricIdeal_homogeneous E F selfMap
  have locus := rationalInstance_locus E F h table P target
  refine a.dynamics_of_cone geom agree stable dom (geometricIdeal E) hom dimension locus ?_
  intro j least φ act
  let g := GeomPossible.loci a agree stable
  have nonzero := GeomGenericCone.x_ne_zero (geometricIdeal E) g locus j least
  have source := GeomGenericCone.source (geometricIdeal E) g hom locus j least
  have generates := GeomGenericCone.generates (geometricIdeal E) j
  have tr := GeomGenericCone.trdeg_two (geometricIdeal E) hom dimension j nonzero
  obtain ⟨G, member, action⟩ := act
  have raw : ActsOnChart (geometricIdeal E) j φ (mapChart (algebraMap K (Closure.F K)) F) := by
    change G ∈ (atlas E F h).map (mapChart (algebraMap K (Closure.F K))) at member
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp member
    exact original_action E F h j nonzero φ c hc action
  have expected : IsLeast {i : Fin d | ∃ z : NormalPoint (Closure.F K) d,
      z.val ∈ zeroLocus (Closure.F K) (geometricIdeal E) ∧ z.val i ≠ 0} j := by
    simpa only [a, locus] using least
  obtain ⟨r,hr,value⟩ := action
  exact mixedGrowth_of_gap g (a.surface_irreducible geom) dom j least
    (GeomGenericCone.f (geometricIdeal E) j) source generates tr φ G member r hr value
    (gap j expected φ raw)

end Q476.Algo.LocalCharts

