import Mathlib.Basic.Complex.Basic
import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SmoothDifferentials

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry

namespace Positive.PlaceFiber

/-- Postcomposing the structure map by an arbitrary base automorphism is
base change along its inverse, with the identity on the total space. -/
theorem big_canonical_postiso {X : Scheme.{0}} (f : X ⟶ Sp ℂ)
    [IsSFT f] [Smooth f] [IsIntegral X] [IsProjective f]
    (e : Sp ℂ ≅ Sp ℂ) (h : Big (canonical f)) :
    Big (canonical (f ≫ e.hom)) := by
  have sq : IsPullback (𝟙 X) (f ≫ e.hom) f e.inv :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  apply (canonical_baseChange sq (constRdim f)).big_iff.mpr
  rw [Scheme.Hom.id_lineMap]
  exact h

end Positive.PlaceFiber

#print axioms Positive.PlaceFiber.big_canonical_postiso
