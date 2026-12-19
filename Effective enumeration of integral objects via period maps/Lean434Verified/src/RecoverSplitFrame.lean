import RecoverSplitLift
import RecoverSplitInverse
import CechEquivariant

open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 1800

variable {S A X Y W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {f : X ⟶ S} {a : A ⟶ S} {p : Y ⟶ X} {x : Y ⟶ D.U}
  (d : Datum D a) (z : pullback p (pullback.fst f a) ⟶ D.R)
  (ht : z ≫ D.t = pullback.fst p (pullback.fst f a) ≫ x)
  (hs : z ≫ D.s = pullback.snd p (pullback.fst f a) ≫ pullback.snd f a ≫ d.obj)
  (he : pullback.snd p (pullback.fst f (base a)) ≫ pullback.snd f (base a) ≫ d.arrow =
    splitRatio (D := D) z x ht)

include he in
theorem split_transport (g : W ⟶ Y) (u v : W ⟶ A)
    (h : g ≫ p ≫ f = u ≫ a) (j : g ≫ p ≫ f = v ≫ a) :
    d.transport u v (h.symm.trans j) =
      D.divide (splitLift g u h ≫ z) (splitLift g v j ≫ z)
        (by simp only [Category.assoc, ht, splitLift_fst_assoc]) := by
  let w := pullback.lift u v (h.symm.trans j)
  have hw : g ≫ p ≫ f = w ≫ base a := by
    rw [base, ← Category.assoc w, show w ≫ pullback.fst a a = u from pullback.lift_fst .., h]
  have eq := congrArg (fun r => splitLift g w hw ≫ r) he
  rw [splitLift_snd_snd_assoc, splitRatio, D.pre_divide] at eq
  refine eq.trans ?_
  apply Atlas.divide_congr
  · rw [← Category.assoc, splitLift_map]
    simp only [w, p1, pullback.lift_fst]
  · rw [← Category.assoc, splitLift_map]
    simp only [w, p2, pullback.lift_snd]

def recoverSplitFrame
    (src : z ≫ D.s = pullback.snd p (pullback.fst f a) ≫ pullback.snd f a ≫ d.obj)
    (ratio : pullback.snd p (pullback.fst f (base a)) ≫ pullback.snd f (base a) ≫ d.arrow =
      splitRatio (D := D) z x ht) : d.Frame (p ≫ f) where
  val g u h := (splitLift g u h ≫ z) ≫ D.inv
  target g u h := by simp only [Category.assoc, Atlas.inv_t, src, splitLift_snd_snd_assoc]
  natural k g u h := by rw [← Category.assoc, ← Category.assoc, splitLift_pre]
  changeLift g u v h j := by
    refine Eq.trans ?_ (inv_join_divide (D := D) (splitLift g u h ≫ z) (splitLift g v j ≫ z)
      (by simp only [Category.assoc, ht, splitLift_fst_assoc]))
    exact Datum.join_congr rfl (split_transport d z ht ratio g u v h j)

theorem recoverSplitFrame_anchor [Etale a] [Surjective a] :
    (recoverSplitFrame d z ht hs he).anchor = x := by
  symm
  apply Datum.Frame.anchor_unique
  intro V g u h
  simp only [recoverSplitFrame, Category.assoc, Atlas.inv_s, ht, splitLift_fst_assoc]

#print axioms recoverSplitFrame_anchor
end
end Bridge434.Cech
