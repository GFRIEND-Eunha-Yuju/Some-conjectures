import OAI.NumberTheory.Transcendence.Geo.Blowup.Construction
import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.IdealSheafData
namespace Positive

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem sign_blow {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Sp ℂ) [IsProjective f] (I J : X.IdealSheafData)
    (hi : I.comap j = ⊤) (hj : J.comap j = ⊤) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X) (i : U ⟶ Y),
      IsOpenImmersion i ∧ i ≫ p = j ∧ IsProjective (p ≫ f) ∧
      ∀ y : Y, (I.comap p).stalk y ≤ (J.comap p).stalk y ∨
        (J.comap p).stalk y ≤ (I.comap p).stalk y := by
  have hC : AlgebraicGeometry.IsNoetherian (Sp ℂ) := by
    change AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of ℂ))
    infer_instance
  have := IsProjective.isQuasiProjective f
  have := IsQuasiProjective.locallyOfFiniteType f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨Y, p, hp⟩ := exists_isBlowup (I ⊔ J)
  have ht : ((I ⊔ J).comap j).IsCartier := by
    have e : (I ⊔ J).comap j = ⊤ :=
      top_unique (hi.ge.trans (comap_mono j le_sup_left))
    rw [e]
    exact isCartier_top
  obtain ⟨i, he, _⟩ := hp.universal j ht
  have sq := hp.isPullback (IsBlowup.id ht) (he.trans (Category.id_comp j).symm)
  refine ⟨Y, p, i, MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    sq.flip inferInstance, he, hp.isProjective_comp (fg _) f, ?_⟩
  intro y
  obtain ⟨b, hb⟩ := exists_le_stalk_comap p hp.isCartier
    (fun b : Bool => if b then I else J) (by simp [iSup_bool_eq, sup_comm]) y
  cases b
  · exact Or.inl ((stalk_mono (comap_mono p
      (show I ≤ I ⊔ J from le_sup_left)) y).trans hb)
  · exact Or.inr ((stalk_mono (comap_mono p
      (show J ≤ I ⊔ J from le_sup_right)) y).trans hb)

end Positive
