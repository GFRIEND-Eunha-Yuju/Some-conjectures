import Q474.Geometry.StandardFiber
import Q474.Geometry.QuotientCut
import Q474.Counter.PatchWidth

open OAI.NumberTheory.Transcendence.Effective
open Q474.Counter Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry

set_option maxHeartbeats 1400000 in
theorem effective_quotient_width :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : α → K) (n m : ℕ)
        (ps : Fin m → List (MvPolynomial (Fin n ⊕ Fin m) K))
        (qs : List (MvPolynomial (Fin m) K)) (t : ℤ) (D C : ℕ),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : ∀ i, g i ≠ 0)
        (_ : ∀ j, ChartZeros j (ps j) qs (coordinateProduct K n)),
      FIND B : ℕ, ∃ P W, PatchBound P ps qs (coordinateProduct K n) ∧
        PatchWidth g P W ∧ B = quotientCut rel t D W C) := by
  eff_intro' α K a rel g n m ps qs t D C hgen ha hr hg hz
  eff_have : getE (coordinateProduct K n)
  · unfold coordinateProduct
    eff
  eff_obtain P hp := effective_patchBound K a rel n m ps qs (coordinateProduct K n) hgen ha hr hz
  all_goals try (eff; done)
  eff_obtain W hw := effective_patch_width α K a rel g P hgen ha hr hg hp.1
  all_goals try (eff; done)
  eff_use quotientCut rel t D W C
  · eff_apply effective_quotientCut rel t D W C <;> eff
  exact ⟨P,W,hp,hw,rfl⟩

end Q474.Geometry
