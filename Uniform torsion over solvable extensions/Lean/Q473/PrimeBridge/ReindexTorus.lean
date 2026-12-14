import Q473.PrimeBridge.TorusLevels

namespace Q473.PrimeBridge

open Q473.DepthBridge Q473.Variety

private def reindexLayer {N J E : Type} [AddCommGroup E] (s : J ≃ N) :
    (N → E) ≃+ (J → E) where
  toFun v j := v (s j)
  invFun v a := v (s.symm a)
  left_inv v := by funext a; exact congrArg v (s.apply_symm_apply a)
  right_inv v := by funext j; exact congrArg v (s.symm_apply_apply j)
  map_add' _ _ := rfl

theorem nonempty_layer_coordinates {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (p : ℕ) [Fact p.Prime] (J : Type) [Fintype J]
    (hJ : Fintype.card J = 2 * A.dim) : Nonempty (LayerCoordinates p J A.Points) := by
  let s : J ≃ Fin (2 * A.dim) := Fintype.equivFinOfCardEq hJ
  let L := torusLevels A ι e p
  refine ⟨⟨fun n hn => (L.coord n hn).trans (reindexLayer s), ?_⟩⟩
  intro m n hm hmn x y h j
  exact L.compatible m n hm hmn x y h (s j)

end Q473.PrimeBridge
