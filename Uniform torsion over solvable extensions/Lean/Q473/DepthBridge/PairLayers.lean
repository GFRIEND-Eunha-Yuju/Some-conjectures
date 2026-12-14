import Q473.DepthBridge.LayerPoints
import Q473.DepthBridge.ProductRealization

/-! Simultaneous coordinates on both factors of a product Tate tower. -/

namespace Q473.DepthBridge

open Q473.PrimeBridge

variable {p : ℕ} [Fact p.Prime] {I N X Y Z : Type} [Fintype I] [Fintype N]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (E : Z ≃+ ((I → X) × Y)) (C : LayerCoordinates p N X)
    (D : LayerCoordinates p (I × N) Y)

noncomputable def pairLayers (a : ℕ) :
    (TateLevel p (I × N) a × TateLevel p (I × N) a) →+ Z :=
  E.symm.toAddMonoidHom.comp
    (((powerPoint (I := I) C a).comp (tateCoordinates p (I × N) a).toAddMonoidHom).prodMap
      ((layerPoint D a).comp (tateCoordinates p (I × N) a).toAddMonoidHom))

theorem pairLayers_apply (a : ℕ) (w : TateLevel p (I × N) a × TateLevel p (I × N) a) :
    E (pairLayers E C D a w) =
      (powerPoint C a (tateCoordinates p (I × N) a w.1),
       layerPoint D a (tateCoordinates p (I × N) a w.2)) :=
  E.apply_symm_apply _

theorem pairLayers_injective (a : ℕ) : Function.Injective (pairLayers E C D a) := by
  intro u v huv
  have h := congrArg E huv
  rw [pairLayers_apply, pairLayers_apply] at h
  apply Prod.ext
  · exact (tateCoordinates p (I × N) a).injective
      (powerPoint_injective (I := I) C a (congrArg Prod.fst h))
  · exact (tateCoordinates p (I × N) a).injective
      (layerPoint_injective D a (congrArg Prod.snd h))

theorem pairLayers_killed (a : ℕ) (x : TateLevel p (I × N) a × TateLevel p (I × N) a) :
    (p ^ a) • pairLayers E C D a x = 0 := by
  apply E.injective
  rw [map_nsmul, pairLayers_apply, map_zero]
  exact Prod.ext (powerPoint_killed C a (tateCoordinates p (I × N) a x.1))
    (layerPoint_killed D a (tateCoordinates p (I × N) a x.2))

theorem pairLayers_onto (a : ℕ) (z : Z) (hz : (p ^ a) • z = 0) :
    ∃ w, pairLayers E C D a w = z := by
  have h : (p ^ a) • E z = 0 := by rw [← map_nsmul, hz, map_zero]
  obtain ⟨u, hu⟩ := powerPoint_onto C a (E z).1 (congrArg Prod.fst h)
  obtain ⟨v, hv⟩ := layerPoint_onto D a (E z).2 (congrArg Prod.snd h)
  obtain ⟨s, hs⟩ := (tateCoordinates p (I × N) a).surjective u
  obtain ⟨t, ht⟩ := (tateCoordinates p (I × N) a).surjective v
  refine ⟨(s, t), E.injective ?_⟩
  rw [pairLayers_apply]
  exact Prod.ext ((congrArg (powerPoint (I := I) C a) hs).trans hu)
    ((congrArg (layerPoint D a) ht).trans hv)

theorem pairLayers_compatible (m n : ℕ) (hmn : m ≤ n) (u v : I × N → ℤ_[p]) :
    (p ^ (n - m)) • pairLayers E C D n (levelMap p (I × N) n u, levelMap p (I × N) n v) =
      pairLayers E C D m (levelMap p (I × N) m u, levelMap p (I × N) m v) := by
  have cast (w : I × N → ℤ_[p]) :
      (fun i => ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))
        (tateCoordinates p (I × N) n (levelMap p (I × N) n w) i)) =
      tateCoordinates p (I × N) m (levelMap p (I × N) m w) := by
    funext i
    exact PadicInt.cast_toZModPow m n hmn (w i)
  apply E.injective
  rw [map_nsmul, pairLayers_apply, pairLayers_apply]
  apply Prod.ext
  · exact (powerPoint_compatible C m n hmn
      (tateCoordinates p (I × N) n (levelMap p (I × N) n u))).trans
        (congrArg (powerPoint (I := I) C m) (cast u))
  · exact (layerPoint_compatible D m n hmn
      (tateCoordinates p (I × N) n (levelMap p (I × N) n v))).trans
        (congrArg (layerPoint D m) (cast v))

end Q473.DepthBridge
