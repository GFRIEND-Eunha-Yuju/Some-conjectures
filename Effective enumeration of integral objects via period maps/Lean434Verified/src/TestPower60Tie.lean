import TestPower60Geometry
import TestFraction60Wall

/-! # Exact integral decomposition on a partially crossed wall

The residual equals one precisely on an effective reduced divisor. Separate
that divisor before clearing denominators.  The fractional part is strictly
less than one, also in the presence of simultaneous jumps. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

section
variable {S : Scheme.{0}} {A : RationalWeilDivisor S} {M R : WeilDivisor S} {v u : ℚ}

def ties (A : RationalWeilDivisor S) (M R : WeilDivisor S) (v : ℚ) := R - rounded A M v

lemma tie_spec (w : window A M R v) (F : PrimeDivisor S) :
    (ties A M R v F = 0 ∨ ties A M R v F = 1) ∧
    (ties A M R v F = 1 ↔ (R F : ℚ) = A F - v * (M F : ℚ) + 1) ∧
    (ties A M R v F = 1 → delta A M v F = 0) := by
  let z := A F - v * (M F : ℚ)
  have h : z ≤ (R F : ℚ) ∧ (R F : ℚ) ≤ z+1 := w F
  have lo : ⌈z⌉ ≤ R F := Int.ceil_le.mpr h.1
  have hi : R F ≤ ⌈z⌉ + 1 := by
    have hh := h.2.trans (add_le_add_left (Int.le_ceil z) 1)
    exact_mod_cast hh
  have e : ties A M R v F = R F - ⌈z⌉ := by rw [ties,Finsupp.sub_apply,rounded_apply]
  have iff : ties A M R v F = 1 ↔ (R F : ℚ) = z + 1 := by
    constructor
    · intro he
      have k : R F = ⌈z⌉ + 1 := by omega
      rw [k,Int.cast_add,Int.cast_one] at h ⊢
      linarith [Int.le_ceil z]
    · intro he
      have k : (⌈z⌉ : ℚ) < (R F : ℚ) := (Int.ceil_lt_add_one z).trans_eq he.symm
      have : ⌈z⌉ < R F := by exact_mod_cast k
      omega
  refine ⟨by omega,iff,fun he ↦ ?_⟩
  have k : R F = ⌈z⌉ + 1 := by omega
  have h' := iff.mp he
  rw [k,Int.cast_add,Int.cast_one] at h'
  rw [delta_apply]
  exact sub_eq_zero.mpr (add_right_cancel h')

lemma vertical_ties (same : ∀ F, M F = 0 → R F = rounded A M u F)
    (F : PrimeDivisor S) (hF : M F = 0) : ties A M R v F = 0 := by
  rw [ties,Finsupp.sub_apply,same F hF]; simp [hF]
end

#print axioms tie_spec
#print axioms vertical_ties
end Q478.Power60
