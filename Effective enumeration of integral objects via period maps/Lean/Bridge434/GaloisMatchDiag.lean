import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.ResidueField

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q478.GaloisMatch

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem eq_of_fromSpecResidueField {W R S : Scheme.{0}} (f g : W ⟶ R) (p : R ⟶ S)
    [FormallyUnramified p] [LocallyOfFiniteType p] (h : f ≫ p = g ≫ p)
    (he : ∀ w : W, W.fromSpecResidueField w ≫ f = W.fromSpecResidueField w ≫ g) :
    f = g := by
  let u := pullback.lift f g h
  have hrange : Set.range u ⊆ Set.range (pullback.diagonal p) := by
    rintro _ ⟨w, rfl⟩
    let r := W.fromSpecResidueField w
    have hu : r ≫ u = (r ≫ f) ≫ pullback.diagonal p := by
      apply pullback.hom_ext
      · simp [u]
      · simpa only [u, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
          Category.comp_id] using (show r ≫ g = r ≫ f from (he w).symm)
    let z := IsLocalRing.closedPoint (W.residueField w)
    have hr : r z = w := W.fromSpecResidueField_apply w z
    rw [← hr]
    exact ⟨(r ≫ f) z, congrArg (fun a => a z) hu.symm⟩
  have hl := IsOpenImmersion.lift_fac (pullback.diagonal p) u hrange
  calc
    f = u ≫ pullback.fst p p := (pullback.lift_fst _ _ _).symm
    _ = u ≫ pullback.snd p p := by
      rw [← hl, Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
    _ = g := pullback.lift_snd _ _ _

#print axioms eq_of_fromSpecResidueField

end Q478.GaloisMatch
