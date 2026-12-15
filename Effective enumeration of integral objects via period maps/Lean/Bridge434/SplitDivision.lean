import CechDivision
import CechExtend
open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
variable {S W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
set_option backward.isDefEq.respectTransparency false

theorem div_triplet (r s t : W ⟶ D.R) (h : r ≫ D.t = s ≫ D.t)
    (k : s ≫ D.t = t ≫ D.t) :
    D.join (D.divide r s h) (D.divide s t k) (by simp [Atlas.divide]) =
      D.divide r t (h.trans k) := by
  have e := GroupoidLaws.assoc (D := D) (D.divide r s h) s (t ≫ D.inv)
    (by simp [Atlas.divide]) (by simp [k])
  refine e.symm.trans ?_
  apply Datum.join_congr
  · exact divide_join (D := D) r s h
  · rfl

theorem div_fixed (r s : W ⟶ D.R) (h : r ≫ D.t = s ≫ D.t)
    (g : W ⟶ W) (a : W ⟶ D.R)
    (hr : ∃ e, D.join (g ≫ r) a e = r)
    (hs : ∃ e, D.join (g ≫ s) a e = s) :
    g ≫ D.divide r s h = D.divide r s h := by
  obtain ⟨er,hr⟩ := hr
  obtain ⟨es,hs⟩ := hs
  rw [D.pre_divide]
  exact (divide_cancel_right (D := D) _ _ a er es).symm.trans
    (Atlas.divide_congr (D := D) hr hs)

#print axioms div_triplet
#print axioms div_fixed
end Bridge434.Cech
