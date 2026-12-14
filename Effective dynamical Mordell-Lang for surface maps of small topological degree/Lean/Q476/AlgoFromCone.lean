import Q476.AlgoSmall
import Q476.GeomGenericConeDegree
import Q476.GenericPullback
import Q476.GenericDegrees

/-! Derive the degree witness in Prop directly from the geometric cone,
dominance and the mixed-degree growth condition. -/
namespace Q476.Algo.Instance

open MvPolynomial
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable {K : Type u} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  {d : ℕ} (a : Instance K d)

set_option maxHeartbeats 700000 in
theorem dynamics_of_cone (geom : a.GeometricInput)
    (agree : a.chartAgreement) (stable : a.chartStability) (dom : a.Dominant)
    (I : Ideal (MvPolynomial (Fin d) (Closure.F K))) [I.IsPrime]
    (hom : I.IsHomogeneous (homogeneousSubmodule (Fin d) (Closure.F K)))
    (dim : Algebra.trdeg (Closure.F K) (MvPolynomial (Fin d) (Closure.F K) ⧸ I) = 3)
    (locus : ∀ x : NormalPoint (Closure.F K) d,
      x ∈ geometricSurface (algebraMap K (Closure.F K)) a.surface ↔
        x.val ∈ zeroLocus (Closure.F K) I)
    (small : a.SmallTopologicalDegree I) : Nonempty a.Dynamics := by
  let g := GeomPossible.loci a agree stable
  have irr : IsIrreducible g.surface := a.surface_irreducible geom
  obtain ⟨j, least, _⟩ := GeomLegalChart.exists_min_chart g 1 irr dom
  have nonzero := GeomGenericCone.x_ne_zero I g locus j least
  have source := GeomGenericCone.source I g hom locus j least
  have generates := GeomGenericCone.generates I j
  have tr := GeomGenericCone.trdeg_two I hom dim j nonzero
  obtain ⟨φ, chart, member, r, hr, action⟩ := GenericPullback.exists_pullback
    g irr dom j least (GeomGenericCone.f I j) source generates
  have growth := small j least φ ⟨chart, member, r, hr, action⟩
  obtain ⟨s, coordinates, _, degrees⟩ := GenericDegrees.degrees
    g irr dom j least (GeomGenericCone.f I j) source generates tr φ chart member r hr action growth
  exact ⟨{
    L := GeomGenericCone.E I j
    sequence := s
    coordinates := coordinates
    dominant := dom
    pivot := j
    least := least
    generic := GeomGenericCone.f I j
    pullback := φ
    relations := source
    chart := chart
    member := member
    scale := r
    unit := hr
    action := action
    generates := generates
    dimension := tr
    degrees := degrees
  }⟩

end Q476.Algo.Instance
