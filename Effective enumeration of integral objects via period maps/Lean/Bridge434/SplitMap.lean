import SplitDivision
open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
variable {S A X Y W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {f : X ⟶ S} {a : A ⟶ S} {p : Y ⟶ X}

def splitMap (p : Y ⟶ X) (f : X ⟶ S) {q : W ⟶ S}
    (i : W ⟶ A) (hi : i ≫ a = q) :
    pullback p (pullback.fst f q) ⟶ pullback p (pullback.fst f a) :=
  restrictMap p (restrictMap f i hi) (restrictMap_fst f i hi)

@[reassoc (attr := simp)] theorem splitMap_fst {q : W ⟶ S}
    (i : W ⟶ A) (hi : i ≫ a = q) :
    splitMap p f i hi ≫ pullback.fst p (pullback.fst f a) =
      pullback.fst p (pullback.fst f q) := restrictMap_fst .. 

@[reassoc (attr := simp)] theorem splitMap_snd {q : W ⟶ S}
    (i : W ⟶ A) (hi : i ≫ a = q) :
    splitMap p f i hi ≫ pullback.snd p (pullback.fst f a) =
      pullback.snd p (pullback.fst f q) ≫ restrictMap f i hi := restrictMap_snd ..

theorem splitMap_comp {V : Scheme.{0}} {q : W ⟶ S} {b : V ⟶ S}
    (i : W ⟶ V) (hi : i ≫ b = q) (j : V ⟶ A) (hj : j ≫ a = b) :
    splitMap p f i hi ≫ splitMap p f j hj =
      splitMap p f (i ≫ j) (by rw [Category.assoc, hj, hi] : (i ≫ j) ≫ a = q) := by
  apply pullback.hom_ext
  · simp
  · simp only [Category.assoc,splitMap_snd,splitMap_snd_assoc,restrictMap_comp]

@[simp] theorem splitMap_id : splitMap p f (𝟙 A) (Category.id_comp a) =
    𝟙 (pullback p (pullback.fst f a)) := by
  apply pullback.hom_ext <;> simp

def splitRatio (z : pullback p (pullback.fst f a) ⟶ D.R)
    (x : Y ⟶ D.U) (ht : z ≫ D.t = pullback.fst p (pullback.fst f a) ≫ x) :
    pullback p (pullback.fst f (base a)) ⟶ D.R :=
  D.divide (splitMap p f (p1 a) (show p1 a ≫ a = base a from rfl) ≫ z)
    (splitMap p f (p2 a) (show p2 a ≫ a = base a from (p1_base a).symm) ≫ z)
    (by simp only [Category.assoc,ht,splitMap_fst_assoc])

end
end Bridge434.Cech
