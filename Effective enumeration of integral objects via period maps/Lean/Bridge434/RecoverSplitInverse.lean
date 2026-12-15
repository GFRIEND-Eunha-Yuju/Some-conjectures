import SplitRatio

open AlgebraicGeometry CategoryTheory

namespace Bridge434.Cech
variable {S W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
set_option backward.isDefEq.respectTransparency false

private theorem undo_left_join (r q : W ⟶ D.R) (h : r ≫ D.t = q ≫ D.s) :
    D.join (r ≫ D.inv) (D.join r q h) (by simp) = q := by
  refine (GroupoidLaws.assoc (D := D) (r ≫ D.inv) r q (by simp) h).symm.trans ?_
  refine Eq.trans ?_ (GroupoidLaws.left (D := D) q)
  apply Datum.join_congr (D := D)
  · rw [GroupoidLaws.inverse', ← Category.assoc, h, Category.assoc]
  · rfl

theorem inv_join_divide (r s : W ⟶ D.R) (h : r ≫ D.t = s ≫ D.t) :
    D.join (r ≫ D.inv) (D.divide r s h) (by simp [Atlas.divide]) = s ≫ D.inv :=
  undo_left_join (D := D) r (s ≫ D.inv) (by simp [h])

theorem join_inv_of_join (r q s : W ⟶ D.R) (h : r ≫ D.t = q ≫ D.s)
    (e : D.join r q h = s) :
    D.join q (s ≫ D.inv) (by rw [← e, Category.assoc, Atlas.inv_s, Atlas.join_t]) =
      r ≫ D.inv := by
  subst s
  refine (undo_left_join (D := D) r
    (D.join q (D.join r q h ≫ D.inv) (by simp)) (by simp [h])).symm.trans ?_
  refine Eq.trans ?_ (GroupoidLaws.right (D := D) (r ≫ D.inv))
  apply Datum.join_congr (D := D)
  · rfl
  · refine (GroupoidLaws.assoc (D := D) r q (D.join r q h ≫ D.inv) h
      (by simp)).symm.trans ?_
    rw [GroupoidLaws.inverse, Atlas.join_s_assoc, Category.assoc, Atlas.inv_t_assoc]

#print axioms inv_join_divide
#print axioms join_inv_of_join
end Bridge434.Cech
