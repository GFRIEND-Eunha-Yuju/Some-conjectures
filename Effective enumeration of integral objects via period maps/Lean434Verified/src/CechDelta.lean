import IntegralFill
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

namespace Bridge434.Cech

universe u

variable {S U R Y X : Scheme.{u}} {p : U ⟶ S} (s t : R ⟶ U)
    (h : s ≫ p = t ≫ p) [hfin : IsFinite (pullback.lift s t h)]

include h hfin

theorem arrow_unique {f : X ⟶ Y} (hf : IntegralLLP f) {a b : Y ⟶ R}
    (hs : a ≫ s = b ≫ s) (ht : a ≫ t = b ≫ t) (he : f ≫ a = f ≫ b) :
    a = b := by
  apply integral_unique hf (i := pullback.lift s t h) he
  apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, hs, ht]

theorem arrow_extend {f : X ⟶ Y} (hf : IntegralLLP f) (x y : Y ⟶ U)
    (he : x ≫ p = y ≫ p) (r : X ⟶ R)
    (hs : r ≫ s = f ≫ x) (ht : r ≫ t = f ≫ y) :
    ∃! g : Y ⟶ R, f ≫ g = r ∧ g ≫ s = x ∧ g ≫ t = y := by
  have sq : r ≫ pullback.lift s t h = f ≫ pullback.lift x y he := by
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, hs, ht]
  obtain ⟨g, ⟨hg, hd⟩, _⟩ := integral_fill hf (i := pullback.lift s t h) r
    (pullback.lift x y he) sq
  have gs : g ≫ s = x := by
    simpa only [Category.assoc, pullback.lift_fst, pullback.lift_snd] using congrArg (fun l => l ≫ pullback.fst p p) hd
  have gt : g ≫ t = y := by
    simpa only [Category.assoc, pullback.lift_fst, pullback.lift_snd] using congrArg (fun l => l ≫ pullback.snd p p) hd
  refine ⟨g, ⟨hg, gs, gt⟩, ?_⟩
  rintro a ⟨ha, has, hat⟩
  exact arrow_unique s t h hf (has.trans gs.symm) (hat.trans gt.symm) (ha.trans hg.symm)

end Bridge434.Cech
