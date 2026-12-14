import Q473.DepthBridge.IntegralLayers
import Q473.DepthBridge.PairLayers
import Q473.DepthBridge.ActualQuotient

/-! Integral blocks of the first component of the product Tate action. -/

namespace Q473.DepthBridge

open Q473.PrimeBridge Q473.ModelBridge Q473.Rank

/-- A decomposition of the first component on geometric points determines
the corresponding integral blocks on the Tate module. -/
theorem layer_blocks {p : ℕ} [Fact p.Prime] {I N X Y Z R H : Type}
    [Fintype I] [Fintype N] [DecidableEq N] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Ring R] [AddCommGroup H]
    (E : Z ≃+ ((I → X) × Y)) (C : LayerCoordinates p N X) (D : LayerCoordinates p (I × N) Y)
    (T : Subring (AddMonoid.End Z)) (ρ : R →+* Module.End ℤ H)
    (c : H ≃ₗ[ℤ] (N → ℤ)) (ev : R → AddMonoid.End X)
    (hc : ∀ f (n : ℕ) (hn : 0 < n) (x y : killedBy X p n), ev f x.val = y.val →
      ∀ a, C.coord n hn y a =
        ∑ b : N, (matrixAction ρ c f a b : ZMod (p ^ n)) * C.coord n hn x b)
    (act : ↥T →+* Module.End ℤ_[p] ((I × N → ℤ_[p]) × (I × N → ℤ_[p])))
    (hact : ∀ a (t : ↥T) u v,
      t.val (pairLayers E C D a (levelMap p (I × N) a u, levelMap p (I × N) a v)) =
        pairLayers E C D a (levelMap p (I × N) a (act t (u, v)).1,
          levelMap p (I × N) a (act t (u, v)).2))
    (hb : ∀ t : ↥T, ∃ f : I → I → R, ∀ z : Z, (E z).2 = 0 →
      ∀ i, (E (t.val z)).1 i = ∑ j, ev (f i j) ((E z).1 j)) :
    ∀ t : ↥T, ∃ f : I → I → R, ∀ u i a, (act t (u, 0)).1 (i, a) =
      ∑ z : I × N, (matrixAction ρ c (f i z.1) a z.2 : ℤ_[p]) * u z := by
  intro t
  obtain ⟨f, hf⟩ := hb t
  refine ⟨f, fun u => ?_⟩
  refine integral_layers C (fun i j => ev (f i j)) (fun i j => matrixAction ρ c (f i j))
    (fun i j => hc (f i j)) u (act t (u, 0)).1 ?_
  intro n _ i
  have h := hf (pairLayers E C D n (levelMap p (I × N) n u, levelMap p (I × N) n 0))
    (by rw [pairLayers_apply]; simp only [map_zero]) i
  rw [hact n t u 0, pairLayers_apply, pairLayers_apply] at h
  exact h

end Q473.DepthBridge
