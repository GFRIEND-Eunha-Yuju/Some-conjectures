import Q476.AlgoVectorEncode
import Q476.AlgoEmbedding

/-! Compare the input list with geometric polynomial vectors evaluated at
arbitrary points of an extension field, including non-rational points. -/

namespace Q476.Algo

variable {K L ι : Type*} [Field K] [Field L] {n d : ℕ}

theorem PolyExpr.toMv_mapCoeffs {σ : Type*} (φ : K →+* L) (p : PolyExpr σ K) :
    (p.mapCoeffs φ).toMv = MvPolynomial.map φ p.toMv := by
  induction p <;> simp [PolyExpr.mapCoeffs, PolyExpr.toMv, *]

namespace VectorCert

variable {ps : List (Form K n d)} {P : ι → Fin d → MvPolynomial (Vars n d) K}

theorem Encodes.baseChange (h : Encodes ps P) (φ : K →+* L) :
    Encodes (ps.map (mapChart φ)) (fun i j => MvPolynomial.map φ (P i j)) := by
  constructor
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨i, hi⟩ := h.1 p hp
    refine ⟨i, fun j => ?_⟩
    rw [mapChart, PolyExpr.toMv_mapCoeffs, hi j]
  · intro i
    obtain ⟨p, hp, he⟩ := h.2 i
    refine ⟨mapChart φ p, List.mem_map.mpr ⟨p, hp, rfl⟩, fun j => ?_⟩
    rw [mapChart, PolyExpr.toMv_mapCoeffs, he j]

theorem Encodes.works_over_iff (h : Encodes ps P) (φ : K →+* L)
    (x : Fin n → Fin d → L) (y : Fin d → L) (m e : ℕ) :
    (∃ p ∈ ps, Works (mapChart φ p) x y m e) ↔
      ∃ i, WorksMv (fun j => MvPolynomial.map φ (P i j)) x y m e := by
  have hL := h.baseChange φ
  constructor
  · rintro ⟨p, hp, ok⟩
    obtain ⟨i, hi⟩ := hL.1 (mapChart φ p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact ⟨i, (works_iff_mv hi x y m e).mp ok⟩
  · rintro ⟨i, ok⟩
    obtain ⟨q, hq, he⟩ := hL.2 i
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨p, hp, (works_iff_mv he x y m e).mpr ok⟩

end VectorCert
end Q476.Algo
