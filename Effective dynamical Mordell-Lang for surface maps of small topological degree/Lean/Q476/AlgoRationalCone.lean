import Q476.AlgoRationalInstance
import Q476.ClosureInput

/-! The surface, starting point and geometric cone used by the solver are
read directly from the original homogeneous equations. -/

namespace Q476.Algo.LocalCharts

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)
  (h : InputValid E F) (table : Growth.RationalTable K) (P : NormalPoint K d)
  (target : List (PolyExpr (Fin d) K))

theorem rationalInstance_normal (x : Fin d → Closure.F K)
    (mem : DNF.Holds (DNF.baseChange (algebraMap K (Closure.F K))
      (rationalInstance E F h table P target).surface) x) :
    ∃ i : Fin d, x i = 1 ∧ ∀ j < i, x j = 0 := by
  change DNF.Holds (DNF.baseChange (algebraMap K (Closure.F K))
    (DNF.inter (ChartFormula.normal id) [⟨E, []⟩])) x at mem
  rw [DNF.baseChange_inter, ChartFormula.baseChange_normal, DNF.holds_inter,
    ChartFormula.normal_iff] at mem
  exact mem.1

theorem rationalInstance_start (legal : OrbitDefined (rationalStep E F h) P) :
    DNF.Holds (rationalInstance E F h table P target).surface P.val := by
  have hits : hit (fun x : NormalPoint K d => x.val) E P = true := by
    have next : (rationalStep E F h P).isSome = true := by
      simpa only [partialIterate_one] using legal 1
    by_contra hp
    simp [rationalStep, hp] at next
  change DNF.Holds (DNF.inter (ChartFormula.normal id) [⟨E, []⟩]) P.val
  rw [DNF.holds_inter, and_iff_right ((ChartFormula.normal_iff id P.val).mpr P.property)]
  simpa [DNF.Holds, Clause.Holds, hit] using hits

noncomputable def geometricIdeal : Ideal (MvPolynomial (Fin d) (Closure.F K)) :=
  equationIdeal (E.map (PolyExpr.mapCoeffs (algebraMap K (Closure.F K))))

theorem geometricIdeal_homogeneous (selfMap : PreservesSurface E F) :
    (geometricIdeal E).IsHomogeneous (homogeneousSubmodule (Fin d) (Closure.F K)) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨n, hom, _⟩ := selfMap p hp
  rw [PolyExpr.toMv_mapCoeffs]
  exact ⟨n, hom.map (algebraMap K (Closure.F K))⟩

theorem rationalInstance_locus (x : NormalPoint (Closure.F K) d) :
    x ∈ geometricSurface (algebraMap K (Closure.F K))
      (rationalInstance E F h table P target).surface ↔
      x.val ∈ zeroLocus (Closure.F K) (geometricIdeal E) := by
  rw [rationalInstance_surface E F h table P target x, geometricIdeal, equationIdeal,
    zeroLocus_span]
  have value (q : PolyExpr (Fin d) K) :
      aeval x.val (q.mapCoeffs (algebraMap K (Closure.F K))).toMv =
        aeval x.val q.toMv := by
    rw [aeval_eq_eval, ← PolyExpr.value_eq_eval]
    exact PolyExpr.value_baseChange q x.val
  constructor
  · rintro hx _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact (value p).trans (hx p hp)
  · intro hx p hp
    rw [← value p]
    exact hx _ ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩

end Q476.Algo.LocalCharts
