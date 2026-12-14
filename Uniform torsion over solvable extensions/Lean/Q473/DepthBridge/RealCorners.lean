import Q473.DepthBridge.SplitPoints
import Q473.DepthBridge.ProductCorners

/-! Ground-field product maps supply the corner equations and the quotient kernel. -/

namespace Q473.DepthBridge

open Q473.Variety Q473.ModelBridge Q473.Main Q473.Rank

variable {K : Type} [Field K] {A : AbelianVariety K}
    {F : IntermediateField K (AlgebraicClosure K)} {r : ℕ}
    (X : BaseChangePoints A F) (P : FinitePower X.variety r)
    {B : AbelianVariety ↥F} (D : BinaryProduct P.variety B)

/-- All three endomorphisms are defined over the ground field of the product.
The kernel of the forward corner is read on its first factor. -/
theorem real_corners (f : GroundMap P.variety B) (u : GroundMap B P.variety)
    (hf : Function.Surjective f.pts) (n : ℕ) (hu : ∀ x, u.pts (f.pts x) = n • x) :
    ∃ e q q' : ↥(fixedEndRing D.variety ⊥), CornerPair e q q' n ∧
      (∀ z, splitEquiv X P D (e.val z) = ((splitEquiv X P D z).1, 0)) ∧
      (∀ z, q.val z = 0 ↔ f.pts ((powerEquiv X P).symm ((splitEquiv X P D z).1)) = 0) := by
  let e := (D.inl.comp D.fst).asEnd
  let q := (D.inr.comp (f.comp D.fst)).asEnd
  let q' := (D.inl.comp (u.comp D.snd)).asEnd
  have he (z : D.variety.Points) : D.points (e.val z) = ((D.points z).1, 0) := by
    change D.points (D.inl.pts (D.fst.pts z)) = _
    rw [D.inl_apply, D.fst_apply]
  have hq (z : D.variety.Points) : D.points (q.val z) = (0, f.pts (D.points z).1) := by
    change D.points (D.inr.pts (f.pts (D.fst.pts z))) = _
    rw [D.inr_apply, D.fst_apply]
  have hq' (z : D.variety.Points) : D.points (q'.val z) = (u.pts (D.points z).2, 0) := by
    change D.points (D.inl.pts (u.pts (D.snd.pts z))) = _
    rw [D.inl_apply, D.snd_apply]
  refine ⟨e, q, q', product_corners (fixedEndRing D.variety ⊥) D.points n f.pts hf
    u.pts hu e q q' he hq hq', ?_, ?_⟩
  · intro z
    rw [splitEquiv_apply, he, splitEquiv_apply]
  · intro z
    rw [splitEquiv_apply]
    change q.val z = 0 ↔ f.pts ((powerEquiv X P).symm (powerEquiv X P (D.points z).1)) = 0
    rw [(powerEquiv X P).symm_apply_apply]
    constructor
    · intro hz
      have h := hq z
      rw [hz, map_zero] at h
      exact congrArg Prod.snd h.symm
    · intro hz
      apply D.points.injective
      rw [hq, hz, map_zero]
      exact Prod.ext rfl rfl

end Q473.DepthBridge
