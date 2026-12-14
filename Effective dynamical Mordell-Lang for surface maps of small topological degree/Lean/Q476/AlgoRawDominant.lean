import Q476.AlgoSmall
import Q476.AlgoRationalInstance

/-! Dominance may be tested on the ordinary nonvanishing locus of the
given tuple. The atlas yields the same value at each point of this locus. -/

namespace Q476.Algo.LocalCharts

open MvPolynomial GeometricSearch
open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)

def Dominant : Prop :=
  {x : NormalPoint (Closure.F K) d | ∀ e ∈ E, aeval x.val e.toMv = 0} ⊆
    closure {y : NormalPoint (Closure.F K) d | ∃ x : NormalPoint (Closure.F K) d,
      (∀ e ∈ E, aeval x.val e.toMv = 0) ∧
      ∃ hn : chartValue (mapChart (algebraMap K (Closure.F K)) F) x.val ≠ 0,
        decode ⟨chartValue (mapChart (algebraMap K (Closure.F K)) F) x.val, hn⟩ = y}

theorem cover_original (h : InputValid E F) (x : Fin d → Closure.F K)
    (point : ∀ e ∈ E, aeval x e.toMv = 0)
    (hn : chartValue (mapChart (algebraMap K (Closure.F K)) F) x ≠ 0) :
    ∃ G ∈ atlas E F h, chartValue (mapChart (algebraMap K (Closure.F K)) G) x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  by_contra! allZero
  let c : Clause (Fin d) K := ⟨E ++ (atlas E F h).flatMap (fun G => List.ofFn G), [F i]⟩
  have sat : feasible (constraints c) = true := by
    apply (clause_iff (L := Closure.F K) c).mpr
    refine ⟨x, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with he | he
      · exact point q he
      obtain ⟨G, hG, hm⟩ := List.mem_flatMap.mp he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
      rw [← PolyExpr.value_baseChange]
      exact congrFun (allZero G hG) j
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      rw [← PolyExpr.value_baseChange]
      exact hi
  obtain ⟨y, hy, ne⟩ := (clause_iff (L := AlgebraicClosure K) c).mp sat
  obtain ⟨N, tested⟩ := (search_spec E F (checkCover E F) (atlas_halts E F h)).2.2
  have jet := jet_of_denominator E F N y i (F i).toMv (ne _ (List.mem_singleton.mpr rfl))
    (fun t => Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  obtain ⟨G,hG,j,hj⟩ := (checkCover_iff E F N (atlas E F h)).mp tested y
    (fun q hq => hy q (List.mem_append.mpr (.inl hq))) ⟨i,jet⟩
  exact hj (hy _ (List.mem_append.mpr (.inr
    (List.mem_flatMap.mpr ⟨G,hG,List.mem_ofFn.mpr ⟨j,rfl⟩⟩))))

theorem dominant_on_atlas (h : InputValid E F) (table : Growth.RationalTable K)
    (P : NormalPoint K d) (target : List (PolyExpr (Fin d) K))
    (dom : Dominant E F) : (rationalInstance E F h table P target).Dominant := by
  intro z hz
  apply closure_mono _ (dom ((rationalInstance_surface E F h table P target z).mp hz))
  rintro y ⟨x,hx,hn,rfl⟩
  obtain ⟨G,hG,nonzero⟩ := cover_original E F h x.val hx hn
  obtain ⟨v, factor⟩ := cone_factor E x.val hx
  have same := decode_cross (v := chartValue (mapChart (algebraMap K (Closure.F K)) F) x.val)
    (w := chartValue (mapChart (algebraMap K (Closure.F K)) G) x.val)
    (by
      intro i j
      simpa only [map_mul, mapped_chart_value E x.val v factor] using
        congrArg v (atlas_valid E F h G hG i j)) hn nonzero
  have step := rationalInstance_agreement E F h table P target
    (mapChart (algebraMap K (Closure.F K)) G) (List.mem_map.mpr ⟨G,hG,rfl⟩) x
    ((rationalInstance_surface E F h table P target x).mpr hx) nonzero
  obtain ⟨domain, value⟩ := (projectiveStep_graph _ _ _).mp step
  exact ⟨x, ⟨(rationalInstance_surface E F h table P target x).mpr hx, domain⟩,
    value.trans same.symm⟩

end Q476.Algo.LocalCharts
