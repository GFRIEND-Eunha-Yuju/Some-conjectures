import Q476.AlgoMixed
import Q476.AlgoDynamical
import Q476.GeomGenericCone

/-! The affine chart is selected by the least coordinate that does not
vanish identically. Growth is required only for the induced pullback. -/

namespace Q476.Algo

open MvPolynomial
open scoped Q476.Algo.Zariski

variable {L : Type*} [Field L] {d : ℕ}

def ActsOnChart (I : Ideal (MvPolynomial (Fin d) L)) [I.IsPrime] (j : Fin d)
    (φ : GeomGenericCone.E I j →ₐ[L] GeomGenericCone.E I j)
    (chart : Fin d → PolyExpr (Fin d) L) : Prop :=
  ∃ r : GeomGenericCone.E I j, r ≠ 0 ∧ ∀ i,
    aeval (GeomGenericCone.f I j) (chart i).toMv = r * φ (GeomGenericCone.f I j i)

namespace Instance

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  (a : Instance K d)

def Dominant : Prop :=
  geometricSurface (algebraMap K (Closure.F K)) a.surface ⊆
    closure (definedValue a.geometricCharts ''
      (geometricSurface (algebraMap K (Closure.F K)) a.surface ∩ atlasDomain a.geometricCharts))

def SmallTopologicalDegree (I : Ideal (MvPolynomial (Fin d) (Closure.F K))) [I.IsPrime] : Prop :=
  ∀ j : Fin d, IsLeast {i : Fin d |
      ∃ z ∈ geometricSurface (algebraMap K (Closure.F K)) a.surface, z.val i ≠ 0} j →
    ∀ φ : GeomGenericCone.E I j →ₐ[Closure.F K] GeomGenericCone.E I j,
      (∃ chart ∈ a.geometricCharts, ActsOnChart I j φ chart) →
        MixedGrowth (Submodule.span (Closure.F K) (Set.range (GeomGenericCone.f I j))) φ

theorem surface_irreducible (geom : a.GeometricInput) :
    IsIrreducible (geometricSurface (algebraMap K (Closure.F K)) a.surface) := by
  letI := geom.irreducible
  have h := (IrreducibleSpace.isIrreducible_univ
    (geometricSurface (algebraMap K (Closure.F K)) a.surface)).image Subtype.val
      continuous_subtype_val.continuousOn
  simpa using h

end Instance
end Q476.Algo
