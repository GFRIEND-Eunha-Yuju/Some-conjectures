import Q476.ClosureDecompose
import Q476.AlgoBaseChange
import Q476.AlgoVectorTransfer
import Q476.AlgoChartFormula

/-! The exceptional locus is intersected with the surface and the
normalization condition before recovering its component equations. -/

namespace Q476.Algo

open scoped Q476.Algo.Zariski

variable {K L : Type*} [Field K] [Field L] {d : ℕ}
  (φ : K →+* L) (charts : List (Fin d → PolyExpr (Fin d) K))
  (S E : DNF (Fin d) K)

def geometricSurface : Set (NormalPoint L d) :=
  {x | DNF.Holds (DNF.baseChange φ S) x.val}

def geometricIntersection : DNF (Fin d) L :=
  DNF.inter (ChartFormula.normal id) (DNF.baseChange φ (DNF.inter S E))

theorem intersection_normal (x : Fin d → L) (h : DNF.Holds (geometricIntersection φ S E) x) :
    ∃ i : Fin d, x i = 1 ∧ ∀ j < i, x j = 0 :=
  (ChartFormula.normal_iff id x).mp ((DNF.holds_inter _ _ x).mp h).1

theorem geometricIntersection_iff (x : NormalPoint L d) :
    DNF.Holds (geometricIntersection φ S E) x.val ↔
      x ∈ geometricSurface φ S ∧ DNF.Holds (DNF.baseChange φ E) x.val := by
  rw [geometricIntersection, DNF.holds_inter, DNF.baseChange_inter, DNF.holds_inter]
  exact and_iff_right ((ChartFormula.normal_iff id x.val).mpr x.property)

theorem geometricSurface_iff (x : NormalPoint K d) :
    mapNormal φ x ∈ geometricSurface φ S ↔ DNF.Holds S x.val :=
  DNF.holds_baseChange_map φ S x.val

theorem homogeneous_over
    (hom : ∀ chart ∈ charts, ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n) :
    ∀ chart ∈ charts.map (mapChart φ), ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n := by
  intro chart hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  obtain ⟨n,hn⟩ := hom q hq
  refine ⟨n,fun j => ?_⟩
  rw [mapChart,PolyExpr.toMv_mapCoeffs]
  intro a ha
  rw [MvPolynomial.coeff_map] at ha
  exact hn j (fun hz => ha (by rw [hz, map_zero]))

variable [DecidableEq L] [Encodable L] [CharZero L] [IsAlgClosed L]
  (N : ℕ) (hbound : HasCurveBound (geometricIntersection φ S E) N)

def recoveredBranches :=
  decomposed (geometricIntersection φ S E) (intersection_normal φ S E) N

include hbound in
theorem recoveredBranches_iff (x : NormalPoint K d) :
    (∃ c, DNF.Holds (recoveredBranches φ S E N c) (mapNormal φ x).val) ↔
      DNF.Holds S x.val ∧ DNF.Holds E x.val := by
  rw [recoveredBranches, ← decomposed_iff _ _ _ hbound, geometricIntersection_iff,
    geometricSurface_iff]
  exact and_congr_right fun _ => DNF.holds_baseChange_map φ E x.val

def recoveredLoci
    (φ : K →+* L) (charts : List (Fin d → PolyExpr (Fin d) K))
    (S E : DNF (Fin d) K) (N : ℕ) (hbound : HasCurveBound (geometricIntersection φ S E) N)
    (hom : ∀ chart ∈ charts, ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n)
    (agree : ∀ chart ∈ charts.map (mapChart φ), ∀ x ∈ geometricSurface φ S,
      ∀ h : chartValue chart x.val ≠ 0,
        projectiveStep (charts.map (mapChart φ)) x = some (decode ⟨chartValue chart x.val,h⟩))
    (stable : ∀ x ∈ geometricSurface φ S, ∀ y,
      projectiveStep (charts.map (mapChart φ)) x = some y → y ∈ geometricSurface φ S) :
    ProjectiveLoci (charts.map (mapChart φ)) (recoveredBranches φ S E N) :=
  decomposedLoci (charts.map (mapChart φ)) (geometricIntersection φ S E)
    (intersection_normal φ S E) N hbound (geometricSurface φ S)
    (homogeneous_over φ charts hom) agree stable
    (fun x hx => ((geometricIntersection_iff φ S E x).mp hx).1)

end Q476.Algo
