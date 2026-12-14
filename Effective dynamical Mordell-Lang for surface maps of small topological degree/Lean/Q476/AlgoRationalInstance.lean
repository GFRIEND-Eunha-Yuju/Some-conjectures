import Q476.AlgoChartImage
import Q476.AlgoRationalStep
import Q476.AlgoPathBaseChange
import Q476.AlgoContinuity
import Q476.ClosureAssembly

namespace Q476.Algo.LocalCharts

open MvPolynomial

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)
  (h : InputValid E F) (table : Growth.RationalTable K) (P : NormalPoint K d)
  (target : List (PolyExpr (Fin d) K))

def rationalInstance : Instance K d where
  table := table
  P := P
  charts := atlas E F h
  homogeneous := atlas_homogeneous E F h
  target := target
  surface := DNF.inter (ChartFormula.normal id) [⟨E, []⟩]

theorem rationalInstance_surface {L : Type*} [Field L] [Algebra K L]
    (x : NormalPoint L d) :
    x ∈ geometricSurface (algebraMap K L) (rationalInstance E F h table P target).surface ↔
      ∀ q ∈ E, aeval x.val q.toMv = 0 := by
  change DNF.Holds (DNF.baseChange (algebraMap K L)
    (DNF.inter (ChartFormula.normal id) [⟨E, []⟩])) x.val ↔ _
  rw [DNF.baseChange_inter, ChartFormula.baseChange_normal, DNF.holds_inter,
    and_iff_right ((ChartFormula.normal_iff id x.val).mpr x.property), DNF.holds_baseChange]
  simp [GeometricSearch.HoldsOver]

theorem rationalInstance_agreement : (rationalInstance E F h table P target).chartAgreement := by
  letI : (equationIdeal E).IsPrime := h.prime
  intro chart member x hx hn
  have point := (rationalInstance_surface E F h table P target x).mp hx
  obtain ⟨v, factor⟩ := cone_factor E x.val point
  change chart ∈ (atlas E F h).map (mapChart (algebraMap K (Closure.F K))) at member
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp member
  apply atlasStep_correct (fun y : NormalPoint (Closure.F K) d => y.val) decode
    ((atlas E F h).map (mapChart (algebraMap K (Closure.F K)))) x
  · exact ⟨_, List.mem_map.mpr ⟨G, hG, rfl⟩, hn⟩
  · intro other hother hne
    obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hother
    refine decode_cross ?_ hne hn
    intro i j
    have cross := (atlas_valid E F h H hH).agree (atlas_valid E F h G hG) h.generic i j
    simpa only [map_mul, mapped_chart_value E x.val v factor] using congrArg v cross

theorem rationalInstance_stability (selfMap : PreservesSurface E F) :
    (rationalInstance E F h table P target).chartStability := by
  intro x hx y step
  have point := (rationalInstance_surface E F h table P target x).mp hx
  let φ := algebraMap K (Closure.F K)
  change (firstChart ((atlas E F h).map (mapChart φ)) x.val).map decode = some y at step
  cases choice : firstChart ((atlas E F h).map (mapChart φ)) x.val with
  | none => simp [choice] at step
  | some v =>
    rw [choice] at step
    have value : decode v = y := Option.some.inj step
    obtain ⟨chart, member, eq⟩ := firstChart_some_mem _ _ _ choice
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp member
    rw [← value]
    apply (rationalInstance_surface E F h table P target (decode v)).mpr
    intro q hq
    obtain ⟨n, hom, _⟩ := selfMap q hq
    have convertEval (z : Fin d → Closure.F K) :
        eval z (MvPolynomial.map φ q.toMv) = aeval z q.toMv := by
      rw [← PolyExpr.toMv_mapCoeffs, ← PolyExpr.value_eq_eval]
      exact PolyExpr.value_baseChange q z
    have zero := chart_image_zero E F h selfMap G hG x.val point q hq
    rw [← convertEval]
    by_contra hn
    apply (eval_decode_ne_zero_iff v (hom.map φ)).mp hn
    rw [convertEval, ← eq]
    exact zero

end Q476.Algo.LocalCharts
