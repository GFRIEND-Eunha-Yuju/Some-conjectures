import Q476.AlgoNormalize
import Q476.AlgoOrbit

namespace Q476.Algo

variable {K L σ : Type*} [Field K] [Field L] {d : ℕ}

/-- The first nonzero coordinate remains one in the extension field. -/
def mapNormal (φ : K →+* L) (x : NormalPoint K d) : NormalPoint L d :=
  ⟨φ ∘ x.val, by
    obtain ⟨i, hi, before⟩ := x.property
    refine ⟨i, ?_, ?_⟩
    · simp only [Function.comp_apply, hi, map_one]
    · intro j hj
      simp only [Function.comp_apply, before j hj, map_zero]⟩

theorem mapNormal_injective (φ : K →+* L) :
    Function.Injective (mapNormal (d := d) φ) := by
  intro x y h
  apply Subtype.ext
  funext i
  exact φ.injective (congrFun (congrArg Subtype.val h) i)

namespace PolyExpr

def mapCoeffs (φ : K →+* L) : PolyExpr σ K → PolyExpr σ L
  | .const a => .const (φ a)
  | .var i => .var i
  | .add p q => .add (mapCoeffs φ p) (mapCoeffs φ q)
  | .mul p q => .mul (mapCoeffs φ p) (mapCoeffs φ q)
  | .pow p n => .pow (mapCoeffs φ p) n

theorem value_mapCoeffs (φ : K →+* L) (p : PolyExpr σ K) (z : σ → K) :
    (p.mapCoeffs φ).value (φ ∘ z) = φ (p.value z) := by
  induction p <;> simp [mapCoeffs, value, *]

end PolyExpr

def mapChart (φ : K →+* L) (chart : Fin d → PolyExpr σ K) : Fin d → PolyExpr σ L :=
  fun j => (chart j).mapCoeffs φ

theorem chartValue_mapChart (φ : K →+* L) (chart : Fin d → PolyExpr σ K) (z : σ → K) :
    chartValue (mapChart φ chart) (φ ∘ z) = φ ∘ chartValue chart z :=
  funext fun j => PolyExpr.value_mapCoeffs φ (chart j) z

theorem chartValue_mapChart_zero_iff (φ : K →+* L)
    (chart : Fin d → PolyExpr σ K) (z : σ → K) :
    chartValue (mapChart φ chart) (φ ∘ z) = 0 ↔ chartValue chart z = 0 := by
  rw [chartValue_mapChart]
  constructor
  · intro h
    funext j
    apply φ.injective
    exact (congrFun h j).trans (map_zero φ).symm
  · intro h
    rw [h]
    exact funext fun _ => map_zero φ

variable [DecidableEq K] [DecidableEq L]

theorem decode_map (φ : K →+* L) (v : {v : Fin d → K // v ≠ 0})
    (w : {w : Fin d → L // w ≠ 0}) (mapped : ∀ i, w.val i = φ (v.val i)) :
    decode w = mapNormal φ (decode v) := by
  have hp : pivot v = pivot w := by
    apply le_antisymm
    · apply pivot_le
      intro hz
      apply pivot_ne_zero w
      rw [mapped, hz, map_zero]
    · apply pivot_le
      intro hz
      apply pivot_ne_zero v
      apply φ.injective
      rw [← mapped, hz, map_zero]
  apply Subtype.ext
  funext i
  change w.val i / w.val (pivot w) = φ (v.val i / v.val (pivot v))
  rw [map_div₀, hp, mapped i, mapped (pivot w)]

/-- The first usable chart and its normalized output commute with the embedding. -/
theorem projectiveStep_map (φ : K →+* L)
    (charts : List (Fin d → PolyExpr (Fin d) K)) (P : NormalPoint K d) :
    projectiveStep (charts.map (mapChart φ)) (mapNormal φ P) =
      (projectiveStep charts P).map (mapNormal φ) := by
  induction charts with
  | nil => rfl
  | cons chart rest ih =>
    rw [List.map_cons, projectiveStep_cons, projectiveStep_cons chart rest P]
    have hz : chartValue (mapChart φ chart) (mapNormal φ P).val = 0 ↔
        chartValue chart P.val = 0 := chartValue_mapChart_zero_iff φ chart P.val
    by_cases h : chartValue chart P.val = 0
    · rw [dif_pos (hz.mpr h), dif_pos h, ih]
    · have hn := mt hz.mp h
      rw [dif_neg hn, dif_neg h]
      exact congrArg some (decode_map φ ⟨chartValue chart P.val, h⟩
        ⟨chartValue (mapChart φ chart) (mapNormal φ P).val, hn⟩
        (fun j => congrFun (chartValue_mapChart φ chart P.val) j))

theorem partialIterate_map (φ : K →+* L)
    (charts : List (Fin d → PolyExpr (Fin d) K)) (n : ℕ) (P : NormalPoint K d) :
    partialIterate (projectiveStep (charts.map (mapChart φ))) n (mapNormal φ P) =
      (partialIterate (projectiveStep charts) n P).map (mapNormal φ) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    cases h : projectiveStep charts P <;> simp [partialIterate, projectiveStep_map, h, ih]

theorem orbitDefined_map_iff (φ : K →+* L)
    (charts : List (Fin d → PolyExpr (Fin d) K)) (P : NormalPoint K d) :
    OrbitDefined (projectiveStep (charts.map (mapChart φ))) (mapNormal φ P) ↔
      OrbitDefined (projectiveStep charts) P := by
  simp [OrbitDefined, partialIterate_map]

theorem hit_mapNormal_iff (φ : K →+* L) (equations : List (PolyExpr (Fin d) K))
    (P : NormalPoint K d) :
    hit (fun p : NormalPoint L d => p.val) (equations.map (PolyExpr.mapCoeffs φ))
      (mapNormal φ P) = true ↔
    hit (fun p : NormalPoint K d => p.val) equations P = true := by
  simp [hit, List.all_eq_true, mapNormal, PolyExpr.value_mapCoeffs]

end Q476.Algo
