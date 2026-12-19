import SplitMap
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
theorem splitRatio_s :
    splitRatio (D := D) z x ht ≫ D.s =
      pullback.snd p (pullback.fst f (base a)) ≫ pullback.snd f (base a) ≫ p1 a ≫ obj := by
  simp only [splitRatio,Atlas.divide,Atlas.join_s,Category.assoc,hs,splitMap_snd_assoc,
    restrictMap_snd_assoc]

include hs in
theorem splitRatio_t :
    splitRatio (D := D) z x ht ≫ D.t =
      pullback.snd p (pullback.fst f (base a)) ≫ pullback.snd f (base a) ≫ p2 a ≫ obj := by
  simp only [splitRatio,Atlas.divide,Atlas.join_t,Category.assoc,Atlas.inv_t,hs,
    splitMap_snd_assoc,restrictMap_snd_assoc]

theorem splitRatio_pull {q : W ⟶ S} (i : W ⟶ pair a) (hi : i ≫ base a = q)
    (j k : W ⟶ A) (hj : i ≫ p1 a = j) (hk : i ≫ p2 a = k)
    (ej : j ≫ a = q) (ek : k ≫ a = q) :
    splitMap p f i hi ≫ splitRatio (D := D) z x ht =
      D.divide (splitMap p f j ej ≫ z) (splitMap p f k ek ≫ z)
        (by simp only [Category.assoc,ht,splitMap_fst_assoc]) := by
  unfold splitRatio
  rw [D.pre_divide]
  apply Atlas.divide_congr
  · rw [← Category.assoc,splitMap_comp]
    subst j
    rfl
  · rw [← Category.assoc,splitMap_comp]
    subst k
    rfl

#print axioms splitRatio_pull
end
end Bridge434.Cech
