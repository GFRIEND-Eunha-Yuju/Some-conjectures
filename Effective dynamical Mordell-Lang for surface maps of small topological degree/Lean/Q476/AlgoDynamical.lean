import Q476.AlgoPower
import Q476.GeomPossible

/-! Function-field geometry is used to prove that the search terminates.
The algorithm never evaluates the degree sequence or operates in the
function field. -/
namespace Q476.Algo.Instance

open CurveBranchSearch
open scoped Q476.Algo.Zariski

universe u

variable {K : Type u} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  {d : ℕ} (a : Instance K d)

structure Dynamics where
  L : Type u
  [field : Field L]
  [algebra : Algebra (Closure.F K) L]
  sequence : DegreeInput
  coordinates : sequence.J = d
  dominant : geometricSurface (algebraMap K (Closure.F K)) a.surface ⊆
    closure (definedValue a.geometricCharts ''
      (geometricSurface (algebraMap K (Closure.F K)) a.surface ∩ atlasDomain a.geometricCharts))
  pivot : Fin d
  least : IsLeast {i : Fin d | ∃ x ∈ geometricSurface (algebraMap K (Closure.F K)) a.surface,
    x.val i ≠ 0} pivot
  generic : Fin d → L
  pullback : L →ₐ[Closure.F K] L
  relations : ∀ q : MvPolynomial (Fin d) (Closure.F K), MvPolynomial.aeval generic q = 0 ↔
    ∀ z ∈ geometricSurface (algebraMap K (Closure.F K)) a.surface,
      z.val pivot = 1 → MvPolynomial.eval z.val q = 0
  chart : Fin d → PolyExpr (Fin d) (Closure.F K)
  member : chart ∈ a.geometricCharts
  scale : L
  unit : scale ≠ 0
  action : ∀ i, MvPolynomial.aeval generic (chart i).toMv = scale * pullback (generic i)
  generates : IntermediateField.adjoin (Closure.F K) (Set.range generic) = ⊤
  dimension : Algebra.trdeg (Closure.F K) L = 2
  degrees : GeomSelected.DegreeData sequence
    (Submodule.span (Closure.F K) (Set.range generic)) pullback

def HasCoveredDynamics : Prop :=
  ∃ w : a.Dynamics, GeomReturnLocus.GraphCover a w.sequence.step.val
    (w.sequence.δ ^ w.sequence.step.val)

theorem possible_of_dynamics (geom : a.GeometricInput) (agree : a.chartAgreement)
    (stable : a.chartStability) (dyn : a.HasCoveredDynamics) :
    a.ProperTarget → ∃ p, a.accept p = true := by
  obtain ⟨w, cover⟩ := dyn
  letI := w.field
  letI := w.algebra
  letI : IrreducibleSpace (GeomPossible.loci a agree stable).surface := geom.irreducible
  have irr : IsIrreducible (GeomPossible.loci a agree stable).surface := by
    have h := (IrreducibleSpace.isIrreducible_univ
      (GeomPossible.loci a agree stable).surface).image Subtype.val
        continuous_subtype_val.continuousOn
    simpa using h
  exact GeomPossible.possible a agree stable geom.target irr w.dominant w.sequence
    w.coordinates cover w.pivot w.least w.generic w.pullback w.relations w.chart
    w.member w.scale w.unit w.action w.generates w.dimension w.degrees

end Q476.Algo.Instance

namespace Q476.Algo.LocalCharts

open Polynomial Growth Growth.StructureTable CurveBranchSearch

variable {n d : ℕ} (p : Fin (n+1) → ℚ)
  (hirr : Irreducible (X ^ (n+1) - ∑ i, C (p i) * X ^ i.val))
  (E : List (PolyExpr (Fin d) (PowerField p hirr)))
  (F : Fin d → PolyExpr (Fin d) (PowerField p hirr)) (h : InputValid E F)
  (P : Fin d → Fin (n+1) → ℚ) (hne : P ≠ 0)
  (target : List (PolyExpr (Fin d) (PowerField p hirr)))

def solveDynamics (selfMap : PreservesSurface E F)
    (prime : (geometricIdeal E).IsPrime)
    (dimension : Algebra.trdeg (Closure.F (PowerField p hirr))
      (MvPolynomial (Fin d) (Closure.F (PowerField p hirr)) ⧸ geometricIdeal E) = 3)
    (target_homogeneous : ∀ q ∈ target, ∃ m, q.toMv.IsHomogeneous m)
    (legal : OrbitDefined (rationalStep E F h) (initialPoint (valid_power_table p hirr) P hne))
    (dyn : (powerInstance p hirr E F h P hne target).HasCoveredDynamics)
    (v : Verifier (Closure.F (PowerField p hirr)) d) (complete : CompleteOnCurves v) :
    {answer : List (ℕ × ℕ) // ∀ m, Covers answer m ↔
      ∃ Q, partialIterate (rationalStep E F h) m (initialPoint (valid_power_table p hirr) P hne) =
          some Q ∧ ∀ q ∈ target.map PolyExpr.toMv, MvPolynomial.eval Q.val q = 0} := by
  refine solvePower p hirr E F h P hne target selfMap prime dimension target_homogeneous
    legal ?_ v complete
  refine (powerInstance p hirr E F h P hne target).possible_of_dynamics ?_ ?_ ?_ dyn
  · exact rationalInstance_geometricInput E F h (rationalTable (valid_power_table p hirr))
      (initialPoint (valid_power_table p hirr) P hne) target selfMap prime dimension target_homogeneous
  · exact rationalInstance_agreement E F h (rationalTable (valid_power_table p hirr))
      (initialPoint (valid_power_table p hirr) P hne) target
  · exact rationalInstance_stability E F h (rationalTable (valid_power_table p hirr))
      (initialPoint (valid_power_table p hirr) P hne) target selfMap

end Q476.Algo.LocalCharts
