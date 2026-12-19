import TestDualIso45
import TestMovableDiv45
import TestUnitClass45

/-! # Positive self-intersection of a very ample line on a surface

Induct on the actual divisor of a section. The unit remainder contributes zero,
and every integral Cartier component has strictly positive evaluation. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false

namespace Positive.Active.Deng.SatSingular.DualCurve45
open Surface44

variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π] [IsIntegral X]
  (dim : topologicalKrullDim X = 2) {A : X.Line} {v : NOne X}

/-- A nonempty effective divisor pairs positively with any real class which
is strictly positive on every integral test curve. -/
theorem pair_pos_of_section_zero {a : X.Raw} (ha : A.Reg a) (hn : a ≠ 0)
    (hz : ∃ y, ¬ IsUnit (a y)) (hv : ∀ t : Numerical.Test X, 0 < ev t v) :
    0 < pair π dim (numClass A) v := by
  obtain ⟨y, hy⟩ := hz
  let P (M : X.Line) (b : X.Raw) : Prop :=
    0 ≤ pair π dim (numClass M) v ∧ (¬ IsUnit (b y) → 0 < pair π dim (numClass M) v)
  suffices h : P A a from h.2 hy
  refine MovableDiv45.section_induction π dim P ?_ ?_ ha hn
  · intro M b hb hu
    exact ⟨by simp [UnitClass45.numClass_eq_zero_of_unit π hb hu], fun h ↦ (h (hu y)).elim⟩
  · intro M b t B s _ hc ih
    have hp : 0 < pair π dim (numClass (B * M)) v := by
      rw [numClass_mul π, map_add, LinearMap.add_apply, pair_cut π dim hc]
      exact add_pos_of_pos_of_nonneg (hv t) ih.1
    exact ⟨hp.le, fun _ ↦ hp⟩

/-- The divisor of a nonzero very ample section cannot be empty in dimension two. -/
theorem pair_pos_of_very_ample (hA : A.IsVeryAmple π)
    (hv : ∀ t : Numerical.Test X, 0 < ev t v) : 0 < pair π dim (numClass A) v := by
  have : Nontrivial X := nontrivial_of_dim (by rw [dim]; exact zero_lt_two)
  obtain ⟨a, ha, x, hx⟩ := hA.globallyGenerated.eff
  exact pair_pos_of_section_zero π dim ha (fun h ↦ hx.ne_zero (congrFun h x))
    (Numerical.exists_zero hA ha) hv

/-- Strict positivity for the actual numerical surface pairing. -/
theorem very_ample_sq_pos (hA : A.IsVeryAmple π) :
    0 < pair π dim (numClass A) (numClass A) :=
  pair_pos_of_very_ample π dim hA (very_ample_test_pos π hA)

#check very_ample_sq_pos
#print axioms pair_pos_of_section_zero
#print axioms pair_pos_of_very_ample
#print axioms very_ample_sq_pos
end Positive.Active.Deng.SatSingular.DualCurve45
