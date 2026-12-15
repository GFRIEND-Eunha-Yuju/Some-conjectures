import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Positive
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem norm_open {D Z : Scheme.{0}} (j : D ⟶ Z) [IsOpenImmersion j]
    [QuasiCompact j] [QuasiSeparated j] :
    IsIso (pullback.snd j.fromNormalization j) := by
  have : IsIso (pullback.snd j j) := inferInstance
  rw [← isIso_comp_left_iff (j.normalizationPullback j),
    Scheme.Hom.normalizationPullback_snd,
    ← isIso_comp_left_iff (pullback.snd j j).toNormalization,
    Scheme.Hom.toNormalization_fromNormalization]
  exact this

#print axioms norm_open
end Positive
