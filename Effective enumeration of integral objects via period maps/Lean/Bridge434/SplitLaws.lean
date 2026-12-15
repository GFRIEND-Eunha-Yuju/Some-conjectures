import SplitRatio
open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
variable {S A X Y W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {f : X ⟶ S} {a : A ⟶ S} {p : Y ⟶ X}

variable (z : pullback p (pullback.fst f a) ⟶ D.R)
    (x : Y ⟶ D.U) (ht : z ≫ D.t = pullback.fst p (pullback.fst f a) ≫ x)
    (obj : A ⟶ D.U)
    (hs : z ≫ D.s = pullback.snd p (pullback.fst f a) ≫ pullback.snd f a ≫ obj)

include hs in
theorem splitRatio_diag :
    splitMap p f (diag a) (diag_base a) ≫ splitRatio (D := D) z x ht =
      pullback.snd p (pullback.fst f a) ≫ pullback.snd f a ≫ obj ≫ D.unit := by
  rw [splitRatio_pull (D := D) z x ht _ _ _ _ (diag_p1 a) (diag_p2 a)
    (Category.id_comp a) (Category.id_comp a)]
  simp only [splitMap_id,Category.id_comp,Atlas.divide,GroupoidLaws.inverse,
    ← Category.assoc,hs]

theorem splitRatio_cocycle :
    ∃ h, D.join (splitMap p f (p12 a) (p12_base a) ≫ splitRatio (D := D) z x ht)
      (splitMap p f (p23 a) (p23_base a) ≫ splitRatio (D := D) z x ht) h =
      splitMap p f (p13 a) (p13_base a) ≫ splitRatio (D := D) z x ht := by
  have e₁ : q1 a ≫ a = tripleBase a := by rw [q1,Category.assoc]; rfl
  have e₃ := (q1_base a).symm.trans e₁
  have e₂ := (q2_base a).trans e₃
  rw [splitRatio_pull (D := D) z x ht _ _ _ _ (p12_p1 a) (p12_p2 a) e₁ e₂,
      splitRatio_pull (D := D) z x ht _ _ _ _ (p23_p1 a) (p23_p2 a) e₂ e₃,
      splitRatio_pull (D := D) z x ht _ _ _ _ (p13_p1 a) (p13_p2 a) e₁ e₃]
  exact ⟨_,div_triplet (D := D) _ _ _ (by simp [ht]) (by simp [ht])⟩

#print axioms splitRatio_cocycle
end
end Bridge434.Cech
