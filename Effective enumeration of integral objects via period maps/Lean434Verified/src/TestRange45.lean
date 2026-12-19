import TestStalk45
import TestDualIso45

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false

namespace Positive.Active.Deng.SatSingular.Stalk45
open DualCurve45

variable {X : Scheme.{0}}

/-- The evaluation of an integral curve test depends only on its image. -/
theorem ev_eq_of_range (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π] [IsIntegral X]
    (dim : topologicalKrullDim X = 2) {t u : Numerical.Test X}
    (h : Set.range t.i = Set.range u.i) : Surface44.ev t = Surface44.ev u := by
  obtain ⟨s, ht⟩ := cutLine_spec π dim t
  obtain ⟨d, hu⟩ := cutLine_spec π dim u
  -- Mutual divisibility identifies the two principal ideals at every stalk.
  have htu : Cut u.i (cutLine π dim t) s := by
    refine ⟨⟨ht.reg, fun x ↦ ?_⟩, ht.regular⟩
    rw [hu.stalk]
    exact le_antisymm
      (Ideal.span_singleton_le_span_singleton.mpr (cut_dvd_of_range_subset ht hu h.le x))
      (Ideal.span_singleton_le_span_singleton.mpr (cut_dvd_of_range_subset hu ht h.ge x))
  apply dualClass_injective π dim
  exact (dualClass_ev_of_cut π dim ht).trans (dualClass_ev_of_cut π dim htu).symm

#print axioms ev_eq_of_range

end Positive.Active.Deng.SatSingular.Stalk45
