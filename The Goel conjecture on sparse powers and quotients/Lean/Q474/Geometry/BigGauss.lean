import Q474.Geometry.PluckerField
import Q474.Geometry.Big
import Q474.Geometry.DifferentialBasis

/-! Bigness from global sections with logarithmic determinant coordinates. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsIntegral X]
  {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1800000 in
theorem big_of_logarithmic_minors (π : X ⟶ Sp K) [IsProper π] [CharZero X.Fn]
    (L : X.Line) (s : (ι → κ) → X.Raw) (hs : ∀ j, L.Reg (s j))
    (x : κ → X.Fn) (hx : ∀ i, x i ≠ 0)
    (j : ι → κ) (c : X.Fn) (hc : c ≠ 0) :
    letI := π.spFn.toAlgebra
    ∀ D : ι → Derivation K X.Fn X.Fn,
    IntermediateField.adjoin K (Set.range x) = ⊤ →
    NoEulerDirection (genericEquations K x) →
    (logPivot x D j).det ≠ 0 →
    Submodule.span X.Fn (Set.range D) = ⊤ →
    (∀ f, X.atGen (s f) = c * (logPivot x D f).det) →
    Big L := by
  let _ := π.spFn.toAlgebra
  intro D hgen hfin hdet hspan coord
  have hne : X.atGen (s j) ≠ 0 := by
    rw [coord]
    exact mul_ne_zero hc hdet
  refine big_of_sectionRatios_algebraic π (hs j) hne s hs ?_
  refine algebraic_of_pluckerRatios x hx hgen hfin D j hdet hspan _ ?_
  intro m i
  apply IntermediateField.subset_adjoin
  refine ⟨Function.update j m i, ?_⟩
  change X.atGen (s (Function.update j m i)) / X.atGen (s j) = _
  rw [coord, coord, mul_div_mul_left _ _ hc, pluckerRatio, logPivot_updateCol]

end Q474.Geometry
