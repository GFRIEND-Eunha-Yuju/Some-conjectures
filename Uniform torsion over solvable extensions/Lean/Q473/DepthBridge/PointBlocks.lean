import Q473.DepthBridge.SplitPoints
import Q473.DepthBridge.ProductGeometry

/-! The power-to-power corner of a product endomorphism has geometric
endomorphisms of the original variety as its entries. -/

namespace Q473.DepthBridge

open Q473.Variety Q473.ModelBridge Q473.Main

variable {K : Type} [Field K] {A : AbelianVariety K}
    {F : IntermediateField K (AlgebraicClosure K)} {r : ℕ}
    (X : BaseChangePoints A F) (P : FinitePower X.variety r)
    {B : AbelianVariety ↥F} (D : BinaryProduct P.variety B)

/-- A point on the first factor is the sum of the coordinate inclusions. -/
private theorem sum_point_inclusions (z : D.variety.Points) (hz : (D.points z).2 = 0) :
    (∑ j, D.inl.pts ((P.inc j).pts (P.points (D.points z).1 j))) = z := by
  have hsum (w : P.variety.Points) : (∑ j, (P.inc j).pts (P.points w j)) = w := by
    apply P.points.injective
    rw [map_sum]
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · rw [P.inc_apply, Pi.single_eq_same]
    · intro j _ hji
      rw [P.inc_apply, Pi.single_eq_of_ne (Ne.symm hji)]
    · simp
  rw [← map_sum, hsum]
  apply D.points.injective
  rw [D.inl_apply]
  exact Prod.ext rfl hz.symm

theorem point_blocks (t : ↥(fixedEndRing D.variety ⊥)) :
    ∃ f : Fin r → Fin r → ↥(geometricEndRing A), ∀ z : D.variety.Points,
      (splitEquiv X P D z).2 = 0 → ∀ i,
        (splitEquiv X P D (t.val z)).1 i =
          ∑ j, (f i j).val ((splitEquiv X P D z).1 j) := by
  let block (i j : Fin r) := (D.inl.comp (P.inc j)).corner ((P.proj i).comp D.fst)
    ⟨t.val, t.property.1⟩
  refine ⟨fun i j => ⟨_, X.geometric (block i j)⟩, ?_⟩
  intro z hz i
  have hsum := sum_point_inclusions X P D z hz
  change X.points (P.points (D.points (t.val z)).1 i) =
    ∑ j, X.points ((block i j).val (X.points.symm (X.points (P.points (D.points z).1 j))))
  conv_lhs =>
    rw [← P.proj_apply, ← D.fst_apply, ← hsum, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [X.points.symm_apply_apply]
  rfl

end Q473.DepthBridge
