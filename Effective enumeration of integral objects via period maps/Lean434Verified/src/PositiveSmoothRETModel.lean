import PositiveSpreadBase

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Spread

namespace Positive
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 2200
set_option backward.isDefEq.respectTransparency false

theorem smoothRETModel (X : SFT (Sp ℂ)) [hs : Smooth X.π] :
    ∃ (R : Subalgebra ℤ ℂ) (_ : Algebra.FiniteType ℤ R) (Y : SFT (Sp R)),
      Smooth Y.π ∧ Nonempty (SFT.Cart (Sp.map (algebraMap R ℂ)) X Y) := by
  obtain ⟨c, T, ⟨U⟩⟩ :=
    (spread_obj (RingTower.fg ℤ ℂ).spec X (sft_fp X)).exists
  obtain ⟨d, hd, h⟩ := (U.spread @Smooth hs).from_scope.exists
  let i : Scope c := Scope.of d hd
  exact ⟨Algebra.adjoin ℤ (d : Set ℂ), RingTower.finiteType_fg ℤ ℂ d,
    T.val i, h ⊥, ⟨U.cart (le_top : i ≤ ⊤)⟩⟩

#print axioms smoothRETModel
end
end Positive
