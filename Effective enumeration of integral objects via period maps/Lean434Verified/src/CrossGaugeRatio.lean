import RecoverSplitInverse

open AlgebraicGeometry CategoryTheory

namespace Bridge434.Cech
noncomputable section
variable {S W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
set_option backward.isDefEq.respectTransparency false

def crossRatio (D : Atlas S) (r s : W ⟶ D.R) (h : r ≫ D.s = s ≫ D.s) :=
  D.join (r ≫ D.inv) s (by rw [Category.assoc, Atlas.inv_t, h])

@[simp] theorem crossRatio_s (r s : W ⟶ D.R) (h : r ≫ D.s = s ≫ D.s) :
    crossRatio D r s h ≫ D.s = r ≫ D.t := by simp [crossRatio]

@[simp] theorem crossRatio_t (r s : W ⟶ D.R) (h : r ≫ D.s = s ≫ D.s) :
    crossRatio D r s h ≫ D.t = s ≫ D.t := by simp [crossRatio]

theorem crossRatio_pre {V : Scheme.{0}} (g : V ⟶ W) (r s : W ⟶ D.R)
    (h : r ≫ D.s = s ≫ D.s) :
    g ≫ crossRatio D r s h = crossRatio D (g ≫ r) (g ≫ s) (by simp [h]) := by
  unfold crossRatio
  rw [D.pre_join]
  exact Datum.join_congr (D := D) (Category.assoc g r D.inv).symm rfl

theorem join_crossRatio (r s : W ⟶ D.R) (h : r ≫ D.s = s ≫ D.s) :
    D.join r (crossRatio D r s h) (by simp) = s := by
  refine (GroupoidLaws.assoc (D := D) r (r ≫ D.inv) s (by simp) (by simp [h])).symm.trans ?_
  refine Eq.trans ?_ (GroupoidLaws.left (D := D) s)
  apply Datum.join_congr (D := D)
  · rw [GroupoidLaws.inverse, ← Category.assoc, h, Category.assoc]
  · rfl

theorem crossRatio_of_join (r q : W ⟶ D.R) (h : r ≫ D.t = q ≫ D.s) :
    crossRatio D r (D.join r q h) (by simp) = q := by
  refine (GroupoidLaws.assoc (D := D) (r ≫ D.inv) r q (by simp) h).symm.trans ?_
  refine Eq.trans ?_ (GroupoidLaws.left (D := D) q)
  apply Datum.join_congr (D := D)
  · rw [GroupoidLaws.inverse', ← Category.assoc, h, Category.assoc]
  · rfl

theorem crossRatio_left (r s t : W ⟶ D.R) (hr : t ≫ D.t = r ≫ D.s)
    (hs : t ≫ D.t = s ≫ D.s) :
    crossRatio D (D.join t r hr) (D.join t s hs) (by simp) =
      crossRatio D r s (hr.symm.trans hs) := by
  refine Eq.trans ?_ (crossRatio_of_join (D := D) (D.join t r hr)
    (crossRatio D r s (hr.symm.trans hs)) (by simp))
  unfold crossRatio
  apply Datum.join_congr (D := D) rfl
  symm
  refine (GroupoidLaws.assoc (D := D) t r (crossRatio D r s (hr.symm.trans hs))
    hr (by simp)).trans ?_
  exact Datum.join_congr (D := D) rfl (join_crossRatio (D := D) r s (hr.symm.trans hs))

theorem crossRatio_right (r s v w : W ⟶ D.R) (h : r ≫ D.s = s ≫ D.s)
    (hr : r ≫ D.t = v ≫ D.s) (hs : s ≫ D.t = w ≫ D.s) :
    D.join v (crossRatio D (D.join r v hr) (D.join s w hs) (by simpa using h)) (by simp) =
      D.join (crossRatio D r s h) w (by simp [hs]) := by
  refine (GroupoidLaws.assoc (D := D) v (D.join r v hr ≫ D.inv) (D.join s w hs)
    (by simp) (by simp [h])).symm.trans ?_
  refine Eq.trans ?_ (GroupoidLaws.assoc (D := D) (r ≫ D.inv) s w (by simp [h]) hs).symm
  exact Datum.join_congr (D := D) (join_inv_of_join (D := D) r v _ hr rfl) rfl

#print axioms crossRatio_left
#print axioms crossRatio_right
end
end Bridge434.Cech
