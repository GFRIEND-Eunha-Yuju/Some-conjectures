import Mathlib
import Q473.Limit.Padic

/-! The standard action of integral invertible matrices on the Tate lattice. -/

namespace Q473.DepthBridge

open Q473.Limit

/-- Transport multiplication of integral column vectors to the closed unit ball. -/
noncomputable instance glAction {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N] :
    MulAction (Matrix.GeneralLinearGroup N ℤ_[p]) ↥(padicLattice p N) where
  smul g x := padicLatticeEquiv p N (g.val.mulVec ((padicLatticeEquiv p N).symm x))
  one_smul x := by
    change padicLatticeEquiv p N
      ((1 : Matrix N N ℤ_[p]).mulVec ((padicLatticeEquiv p N).symm x)) = x
    rw [Matrix.one_mulVec, Equiv.apply_symm_apply]
  mul_smul g h x := by
    change padicLatticeEquiv p N ((g.val * h.val).mulVec ((padicLatticeEquiv p N).symm x)) =
      padicLatticeEquiv p N (g.val.mulVec ((padicLatticeEquiv p N).symm
        (padicLatticeEquiv p N (h.val.mulVec ((padicLatticeEquiv p N).symm x)))))
    rw [Equiv.symm_apply_apply, Matrix.mulVec_mulVec]

variable (p : ℕ) [Fact p.Prime] (N : Type) [Fintype N] [DecidableEq N]

theorem glAction_transport (g : Matrix.GeneralLinearGroup N ℤ_[p]) (u : N → ℤ_[p]) :
    g • padicLatticeEquiv p N u = padicLatticeEquiv p N (g.val.mulVec u) := by
  change padicLatticeEquiv p N
    (g.val.mulVec ((padicLatticeEquiv p N).symm (padicLatticeEquiv p N u))) = _
  rw [Equiv.symm_apply_apply]

/-- The same action in ambient rational coordinates. -/
theorem glAction_apply (g : Matrix.GeneralLinearGroup N ℤ_[p])
    (x : ↥(padicLattice p N)) (a : N) :
    (g • x : ↥(padicLattice p N)).val a = ∑ b, ((g.val a b : ℤ_[p]) : ℚ_[p]) * x.val b := by
  obtain ⟨u, rfl⟩ := (padicLatticeEquiv p N).surjective x
  rw [glAction_transport]
  change ((∑ b, g.val a b * u b : ℤ_[p]) : ℚ_[p]) =
    ∑ b, (g.val a b : ℚ_[p]) * (u b : ℚ_[p])
  simp only [PadicInt.coe_sum, PadicInt.coe_mul]

end Q473.DepthBridge
