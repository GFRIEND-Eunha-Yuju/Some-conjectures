module

public import OAI.NumberTheory.EffectiveVojta.Transfer.StandardNumberField

/-! Relate the arithmetic Jacobian's finite places to Mathlib's absolute values. -/

@[expose] public section
noncomputable section

namespace Q472Search

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Transfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- The Mathlib absolute value attached to the same height-one prime. -/
abbrev toFinite (v : FinPlace K) : NumberField.FinitePlace K := v.mathlib

@[simp] theorem toFinite_maximalIdeal (v : FinPlace K) :
    (toFinite v).maximalIdeal = v :=
  NumberField.FinitePlace.maximalIdeal_mk v

theorem toFinite_injective (K : Type) [Field K] [NumberField K] :
    Function.Injective (toFinite (K := K)) :=
  (NumberField.FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective

/-- The two normalizations agree on the test for local units. -/
theorem hit_zero_of_one (v : FinPlace K) (x : Kˣ) (h : toFinite v (x : K) = 1) :
    RealWorld.hit (x : K) (Place.fin v) = 0 := by
  have hlog : RealWorld.logAbs (x : K) (Place.fin v) = 0 := by
    change Real.log ((toFinite v (x : K)) ^ (v.deg : ℝ)⁻¹) = 0
    rw [h, Real.one_rpow, Real.log_one]
  change (if RealWorld.logAbs (x : K) (Place.fin v) = 0 then (0 : ℝ)
    else OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step (Place.fin v)) = 0
  exact if_pos hlog

end Q472Search
