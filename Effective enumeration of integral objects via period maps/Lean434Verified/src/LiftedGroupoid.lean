import CechAtlas

/-! # Groupoid laws for an atlas with a Cartesian target square

A lifted arrow is determined by its image and its target.  Thus all five
laws can be checked after projecting to the original atlas and comparing
the targets.  The bases of the two atlases may be unrelated.
-/
open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech
universe v
variable {S S' T : Scheme.{v}} {R : Atlas S'} {D : Atlas S}
  {r : R.R ⟶ D.R} {u : R.U ⟶ D.U}
  (ht : IsPullback r R.t D.t u) (hs : R.s ≫ u = r ≫ D.s)

namespace LiftedGroupoid

include ht hs

/-- The map on arrows preserves composable pairs. -/
theorem composable {a b : T ⟶ R.R} (h : a ≫ R.t = b ≫ R.s) :
    (a ≫ r) ≫ D.t = (b ≫ r) ≫ D.s := by
  rw [Category.assoc, ht.w, ← Category.assoc, h, Category.assoc, hs, Category.assoc]

/-- A single multiplication equation on the universal composable pair
implies compatibility of joins on all test schemes. -/
theorem join_map (hm : R.mul ≫ r = D.join (pullback.fst R.t R.s ≫ r)
    (pullback.snd R.t R.s ≫ r) (composable ht hs pullback.condition))
    (a b : T ⟶ R.R) (h : a ≫ R.t = b ≫ R.s) :
    R.join a b h ≫ r = D.join (a ≫ r) (b ≫ r) (composable ht hs h) := by
  change (pullback.lift a b h ≫ R.mul) ≫ r = _
  rw [Category.assoc, hm, D.pre_join]
  simp only [pullback.lift_fst_assoc, pullback.lift_snd_assoc]

end LiftedGroupoid

open LiftedGroupoid

variable (he : R.unit ≫ r = u ≫ D.unit) (hi : R.inv ≫ r = r ≫ D.inv)
include ht hs he hi

/-- Transfer the laws using compatibility of joins of generalized arrows.
Only the target square needs to be Cartesian. -/
theorem GroupoidLaws.of_target_isPullback_join [GroupoidLaws D]
    (hj : ∀ {X : Scheme.{v}} (a b : X ⟶ R.R) (h : a ≫ R.t = b ≫ R.s),
      R.join a b h ≫ r = D.join (a ≫ r) (b ≫ r) (composable ht hs h)) :
    GroupoidLaws R where
  left a := by
    apply ht.hom_ext
    · simpa only [hj, Category.assoc, he, reassoc_of% hs] using
        (GroupoidLaws.left (D := D) (a ≫ r))
    · exact R.join_t ..
  right a := by
    apply ht.hom_ext
    · simpa only [hj, Category.assoc, he, ← reassoc_of% ht.w] using
        (GroupoidLaws.right (D := D) (a ≫ r))
    · rw [R.join_t, Category.assoc, Category.assoc, R.unit_t, Category.comp_id]
  inverse a := by
    apply ht.hom_ext
    · simpa only [hj, Category.assoc, hi, he, reassoc_of% hs] using
        (GroupoidLaws.inverse (D := D) (a ≫ r))
    · rw [R.join_t, Category.assoc, R.inv_t, Category.assoc, Category.assoc,
        R.unit_t, Category.comp_id]
  inverse' a := by
    apply ht.hom_ext
    · simpa only [hj, Category.assoc, hi, he, ← reassoc_of% ht.w] using
        (GroupoidLaws.inverse' (D := D) (a ≫ r))
    · rw [R.join_t, Category.assoc, Category.assoc, R.unit_t, Category.comp_id]
  assoc a b c h k := by
    apply ht.hom_ext
    · simpa only [hj] using (GroupoidLaws.assoc (D := D) (a ≫ r) (b ≫ r) (c ≫ r)
        (composable ht hs h) (composable ht hs k))
    · rw [R.join_t, R.join_t, R.join_t]

/-- Lift the groupoid laws through the target pullback. The multiplication
hypothesis is one equality of scheme morphisms on `pullback R.t R.s`. -/
theorem GroupoidLaws.of_target_isPullback [GroupoidLaws D]
    (hm : R.mul ≫ r = D.join (pullback.fst R.t R.s ≫ r)
      (pullback.snd R.t R.s ≫ r) (composable ht hs pullback.condition)) :
    GroupoidLaws R :=
  GroupoidLaws.of_target_isPullback_join ht hs he hi (join_map ht hs hm)

#print axioms GroupoidLaws.of_target_isPullback_join
#print axioms GroupoidLaws.of_target_isPullback

end Bridge434.Cech
