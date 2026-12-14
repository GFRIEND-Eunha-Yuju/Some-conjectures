import Q476.AlgoSelected
import Q476.AlgoPathBaseChange

/-! Test whether the target already contains the surface before looking for
a candidate. Properness is needed only on the second branch. -/

namespace Q476.Algo.Instance

open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  {d : ℕ} (a : Instance K d)

def wholeTest : Bool :=
  verifyImplication (DNF.inter (ChartFormula.normal id) a.surface)
    (exceptionFormula a.target [])

def ProperTarget : Prop :=
  ∃ x : NormalPoint (Closure.F K) d,
    x ∈ geometricSurface (algebraMap K (Closure.F K)) a.surface ∧
    ¬ DNF.Holds (DNF.baseChange (algebraMap K (Closure.F K))
      (exceptionFormula a.target [])) x.val

theorem proper_of_wholeTest (h : ¬ a.wholeTest = true) : a.ProperTarget := by
  by_contra hp
  apply h
  apply (verifyImplication_geometric_iff (L := Closure.F K) _ _).mpr
  intro x hx
  rw [DNF.baseChange_inter, ChartFormula.baseChange_normal, DNF.holds_inter,
    ChartFormula.normal_iff] at hx
  by_contra ht
  exact hp ⟨⟨x, hx.1⟩, hx.2, ht⟩

theorem whole_hit (h : a.wholeTest = true) (stable : a.chartStability)
    (start : DNF.Holds a.surface a.P.val)
    (f : NormalPoint K d → Option (NormalPoint K d)) (defined : OrbitDefined f a.P)
    (atlas : AtlasOnOrbit Subtype.val decode a.charts f a.P) (n : ℕ) :
    ∃ Q, partialIterate f n a.P = some Q ∧
      ∀ p ∈ a.target.map PolyExpr.toMv, MvPolynomial.eval Q.val p = 0 := by
  have inside : ∀ m, DNF.Holds a.surface (orbitPoint f a.P defined m).val := by
    intro m
    induction m with
    | zero => exact start
    | succ m ih =>
      apply (geometricSurface_iff (algebraMap K (Closure.F K)) a.surface _).mp
      apply stable _ ((geometricSurface_iff (algebraMap K (Closure.F K)) a.surface _).mpr ih)
      have step : projectiveStep a.charts (orbitPoint f a.P defined m) =
          some (orbitPoint f a.P defined (m+1)) :=
        atlasOrbit_next Subtype.val decode a.charts f a.P defined atlas m
      simp only [geometricCharts, projectiveStep_map, step, Option.map_some]
  refine ⟨orbitPoint f a.P defined n, partialIterate_orbitPoint f a.P defined n, ?_⟩
  have mem := verifyImplication_sound (DNF.inter (ChartFormula.normal id) a.surface)
    (exceptionFormula a.target []) h (orbitPoint f a.P defined n).val
    ((DNF.holds_inter _ _ _).mpr
      ⟨(ChartFormula.normal_iff id _).mpr (orbitPoint f a.P defined n).property, inside n⟩)
  apply (hit_iff_of_map Subtype.val a.target _ rfl (orbitPoint f a.P defined n)).mp
  simpa only [exceptionHit, unionHit, List.any_nil, Bool.or_false] using
    (exceptionFormula_iff a.target [] (orbitPoint f a.P defined n)).mp mem

/-- Uniform output including the whole-surface target. No search is run
for a growth witness in the whole-surface case. -/
def solve (agree : a.chartAgreement) (stable : a.chartStability)
    (start : DNF.Holds a.surface a.P.val)
    (f : NormalPoint K d → Option (NormalPoint K d)) (defined : OrbitDefined f a.P)
    (atlas : AtlasOnOrbit Subtype.val decode a.charts f a.P)
    (possible : a.ProperTarget → ∃ p, a.accept p = true)
    (N : a.ProperTarget → ℕ)
    (bound : ∀ h, HasCurveBound (a.exceptionalOver (a.select (possible h)).val) (N h))
    (checked : ∀ h, ProjectiveInput.Checked
      (a.accepted (a.select (possible h)).val (a.select (possible h)).property).input
      (atlasOrbit_defined Subtype.val decode a.charts f a.P defined atlas)
      (a.select (possible h)).val.step
      (componentTests (algebraMap K (Closure.F K)) a.charts (a.select (possible h)).val.step
        (a.geometricBranches (a.select (possible h)).val (N h)))) :
    {answer : List (ℕ × ℕ) // ∀ n, Covers answer n ↔
      ∃ Q, partialIterate f n a.P = some Q ∧
        ∀ p ∈ a.target.map PolyExpr.toMv, MvPolynomial.eval Q.val p = 0} :=
  if whole : a.wholeTest = true then
    ⟨allTimes, fun n => ⟨fun _ => a.whole_hit whole stable start f defined atlas n,
      fun _ => covers_allTimes n⟩⟩
  else
    let h := a.proper_of_wholeTest whole
    a.solve_selected (possible h) (N h) (bound h) agree stable start f defined atlas (checked h)

end Q476.Algo.Instance
