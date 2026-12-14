import Mathlib
import Q473.DepthBridge.GLAction

/-! The standard action on the integral lattice is faithful and jointly continuous. -/

namespace Q473.DepthBridge

open Q473.Limit

variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]

/-- The action determines the integral matrix by its values on integral vectors. -/
instance glFaithful :
    FaithfulSMul (Matrix.GeneralLinearGroup N ℤ_[p]) ↥(padicLattice p N) where
  eq_of_smul_eq_smul := by
    intro g h heq
    apply Units.ext
    apply Matrix.ext_iff_mulVec.mpr
    intro u
    have hvec := heq (padicLatticeEquiv p N u)
    rw [glAction_transport, glAction_transport] at hvec
    exact (padicLatticeEquiv p N).injective hvec

/-- Joint continuity follows coordinatewise from the matrix formula. -/
instance glContinuous :
    ContinuousSMul (Matrix.GeneralLinearGroup N ℤ_[p]) ↥(padicLattice p N) where
  continuous_smul := by
    have hval : Continuous (fun g : Matrix.GeneralLinearGroup N ℤ_[p] => g.val) :=
      Units.continuous_val
    have hcoe : Continuous (fun x : ℤ_[p] => (x : ℚ_[p])) := continuous_subtype_val
    have hcoord : Continuous (fun x : ↥(padicLattice p N) => x.val) := continuous_subtype_val
    have h : Continuous (fun z : Matrix.GeneralLinearGroup N ℤ_[p] × ↥(padicLattice p N) =>
        (z.1 • z.2 : ↥(padicLattice p N)).val) := by
      apply continuous_pi
      intro a
      simp only [glAction_apply p N]
      apply continuous_finsetSum
      intro b _
      exact (hcoe.comp (hval.matrix_elem a b)).fst'.mul
        ((continuous_apply b).comp hcoord).snd'
    exact continuous_induced_rng.2 h

end Q473.DepthBridge
