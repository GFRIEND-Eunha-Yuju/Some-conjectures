import Q473.DepthBridge.PairLayers
import Q473.DepthBridge.FunctorialAction

/-! The integral representation on a product and its first projection. -/

namespace Q473.DepthBridge

open Q473.PrimeBridge

/-- The representation reconstructed from the two towers carries the geometric
projection to the first coordinate projection on the integral Tate lattice. -/
theorem pair_representation {p : ℕ} [Fact p.Prime] {I N X Y Z : Type}
    [Fintype I] [Fintype N] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (T : Subring (AddMonoid.End Z)) (E : Z ≃+ ((I → X) × Y))
    (C : LayerCoordinates p N X) (D : LayerCoordinates p (I × N) Y)
    (e : ↥T) (he : ∀ z, E (e.val z) = ((E z).1, 0)) :
    ∃ act : ↥T →+* Module.End ℤ_[p] ((I × N → ℤ_[p]) × (I × N → ℤ_[p])),
      (∀ u v, act e (u, v) = (u, 0)) ∧
      ∀ a (t : ↥T) u v,
        t.val (pairLayers E C D a (levelMap p (I × N) a u, levelMap p (I × N) a v)) =
          pairLayers E C D a (levelMap p (I × N) a (act t (u, v)).1,
            levelMap p (I × N) a (act t (u, v)).2) := by
  obtain ⟨act, hact⟩ := lift_product_action T (pairLayers E C D)
    (pairLayers_injective E C D) (pairLayers_killed E C D)
    (pairLayers_onto E C D) (pairLayers_compatible E C D)
  refine ⟨act, ?_, hact⟩
  intro u v
  apply (lift_product_point (pairLayers E C D) (pairLayers_injective E C D)
    (pairLayers_killed E C D) (pairLayers_onto E C D)
    (pairLayers_compatible E C D) e.val u v).unique
  · exact fun a => hact a e u v
  · intro a
    apply E.injective
    rw [he, pairLayers_apply, pairLayers_apply]
    simp only [map_zero]

end Q473.DepthBridge
