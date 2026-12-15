import SplitRatio

open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {S A X Y W V : Scheme.{0}} {f : X ⟶ S} {a : A ⟶ S} {p : Y ⟶ X}
  (g : W ⟶ Y) (u : W ⟶ A) (h : g ≫ p ≫ f = u ≫ a)

def splitLift : W ⟶ pullback p (pullback.fst f a) :=
  pullback.lift g (pullback.lift (g ≫ p) u (by rw [Category.assoc, h] :
    (g ≫ p) ≫ f = u ≫ a)) (by rw [pullback.lift_fst])

@[reassoc (attr := simp)] theorem splitLift_fst :
    splitLift g u h ≫ pullback.fst p (pullback.fst f a) = g := by
  simp only [splitLift, pullback.lift_fst]

@[reassoc (attr := simp)] theorem splitLift_snd_snd :
    splitLift g u h ≫ pullback.snd p (pullback.fst f a) ≫ pullback.snd f a = u := by
  simp only [splitLift, pullback.lift_snd_assoc, pullback.lift_snd]

theorem splitLift_pre (k : V ⟶ W) :
    k ≫ splitLift g u h = splitLift (k ≫ g) (k ≫ u)
      (by simp [h] : (k ≫ g) ≫ p ≫ f = (k ≫ u) ≫ a) := by
  apply pullback.hom_ext
  · simp
  · apply pullback.hom_ext <;> simp [splitLift]

theorem splitLift_map {B : Scheme.{0}} {b : B ⟶ S} (i : A ⟶ B) (hi : i ≫ b = a) :
    splitLift g u h ≫ splitMap p f i hi = splitLift g (u ≫ i)
      (by rw [Category.assoc, hi, h] : g ≫ p ≫ f = (u ≫ i) ≫ b) := by
  apply pullback.hom_ext
  · simp
  · apply pullback.hom_ext <;> simp [splitLift]

#print axioms splitLift_pre
#print axioms splitLift_map
end
end Bridge434.Cech
