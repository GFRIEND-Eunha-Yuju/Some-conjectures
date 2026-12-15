import PositiveDescendTarget
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.EffectiveVojta

namespace Positive
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 3000
set_option backward.isDefEq.respectTransparency false

theorem reduced_complex_of_pullback (Z : SchFT qbar) [AlgebraicGeometry.IsReduced Z.X]
    {W : Scheme.{0}} {b : W ⟶ Z.X} {π : W ⟶ Sp ℂ}
    (sq : IsPullback b π Z.π (Sp.map (algebraMap qbar ℂ))) :
    AlgebraicGeometry.IsReduced W := by
  let U := Z.π.smoothLocus
  have hd : IsDominant U.ι := by
    constructor
    change Dense (Set.range U.ι)
    rw [U.range_ι]
    exact Z.π.dense_smoothLocus_of_perfectField
  have hs : Smooth (U.ι ≫ Z.π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique (fun x _ => x.property)
  have := IsSchemeTheoreticallyDominant.of_isDominant U.ι
  have hb : Flat b := MorphismProperty.of_isPullback sq.flip (by infer_instance)
  have hp : Smooth (pullback.snd U.ι b ≫ π) :=
    MorphismProperty.of_isPullback ((IsPullback.of_hasPullback U.ι b).paste_vert sq) hs
  have := Smooth.isReduced (pullback.snd U.ι b ≫ π)
  exact IsSchemeTheoreticallyDominant.isReduced (pullback.snd U.ι b)

theorem reduced_complex (Z : SchFT qbar) [AlgebraicGeometry.IsReduced Z.X] :
    AlgebraicGeometry.IsReduced (pullback Z.π (Sp.map (algebraMap qbar ℂ))) :=
  reduced_complex_of_pullback Z (IsPullback.of_hasPullback _ _)

end Positive
