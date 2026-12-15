import OAI.NumberTheory.Transcendence.Eff.Galois
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.Geo.Spread.Models

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Spread

namespace Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2200
set_option backward.isDefEq.respectTransparency false

private theorem genField_mono :
    Monotone (fun i : Finset qbar => genField i.toList) := by
  intro i j hij
  apply (genField_le _ _).mpr
  intro x hx
  exact mem_genField _ (Finset.mem_toList.mpr (hij (Finset.mem_toList.mp hx)))

@[implicit_reducible] private def targetTower : RingTower (WithTop (Finset qbar)) :=
  (RingTower.intermediateFieldsStages (fun i : Finset qbar => genField i.toList)
    genField_mono).withTop (A := CommRingCat.of qbar)
      (fun i => CommRingCat.ofHom
        (IntermediateField.inclusion (nf_le_qbar (genField i.toList))).toRingHom)
      (fun _ _ _ => by ext; rfl)

private instance : targetTower.Good := by
  classical
  unfold targetTower
  apply RingTower.good_withTop
  · intro x
    refine ⟨{x}, (⟨x.val, mem_genField ({x} : Finset qbar).toList (x := x)
      (by simp)⟩ : genField ({x} : Finset qbar).toList), ?_⟩
    exact Subtype.ext rfl
  · intro i a b e
    have hab : a = b := Subtype.ext (congrArg (fun x : qbar => x.val) e)
    exact ⟨i, le_rfl, by rw [hab]⟩

private theorem target_square {S T : Scheme.{0}} (u : S ⟶ T)
    (W : SFT S) (Y : SFT T) (e : W ≅ Y.baseChange u) :
    ∃ b : W.X ⟶ Y.X, IsPullback b W.π Y.π u := by
  refine ⟨(SFT.Cart.ofIso e).hom ≫ (Y.cart u).hom, ?_⟩
  simpa only [Category.id_comp] using
    (SFT.Cart.ofIso e).pb.paste_horiz (Y.cart u).pb

theorem spread_target (W : SchFT qbar) (hs : Smooth W.π) (hp : IsProjective W.π) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (Y : SchFT F),
      Smooth Y.π ∧ IsProjective Y.π ∧ ∃ b : W.X ⟶ Y.X,
        IsPullback b W.π Y.π (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) := by
  obtain ⟨i, Y, hY, ⟨e⟩⟩ :=
    (sft_descends targetTower.spec W (sft_fp W) (@Smooth ⊓ @IsProjective) ⟨hs, hp⟩).exists
  refine ⟨genField i.toList, inferInstance, Y, hY.1, hY.2, ?_⟩
  exact target_square (Sp.map (IntermediateField.inclusion
    (nf_le_qbar (genField i.toList))).toRingHom) W Y e

#print axioms spread_target
end
end Positive

