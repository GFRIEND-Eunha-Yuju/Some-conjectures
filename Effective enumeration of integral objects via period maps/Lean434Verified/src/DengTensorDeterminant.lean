import DengTensorInclusion

/-! # Determinant calculation for the ordinary tensor criterion

For a line injection into a tensor power, the determinant of its two-term
complex is defined without assuming that the cokernel is locally free.
The numerical assertion on that determinant remains a separate hypothesis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open Higgs SymBoundary
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {D : Set X} {n k ℓ : ℕ}
    {E M : ModSh.{0,0,0} X.𝒪} {H : X.Line}

private theorem unitRank (X : Scheme.{0}) : X.𝒪.self.VBOfRank 1 := by
  change (1 : X.Line).toMod.VBOfRank 1
  exact ModSh.vbOfRank_of_freeAt (fun x => (1 : X.Line).freeAt x) (by simp)

theorem power_rank (h : M.VBOfRank n) (d : ℕ) : (power M d).VBOfRank (n ^ d) := by
  induction d with
  | zero => rw [pow_zero]; exact unitRank X
  | succ d ih => rw [pow_succ']; exact h.tensor ih

/-- Includes tensor degree zero and bundles of rank zero. -/
theorem det_power (h : M.VBOfRank n) (d : ℕ) :
    (power M d).detLine.Isomorphic (M.detLine ^ (d * n ^ (d-1))) := by
  induction d with
  | zero =>
    rw [Nat.zero_mul,pow_zero]
    exact LineBundle.isomorphic_iff_equiv.mpr
      ⟨(unitRank X).detEquiv.symm.trans X.𝒪.self.exteriorOne⟩
  | succ d ih =>
    have e := (detLine_tensor h (power_rank h d)).trans
      ((LineBundle.Isomorphic.refl _).mul (ih.pow n))
    rw [← pow_mul, ← pow_add] at e
    have he : n ^ d + d * n ^ (d - 1) * n = (d + 1) * n ^ (d + 1 - 1) := by
      cases d with
      | zero => simp
      | succ d => simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [he] at e
    exact e

variable [IsIntegral X]

/-- One comparison, only for the two-term determinant on this model,
suffices. No local freeness, splitting or saturation of the image is used. -/
theorem big_of_tensor_det [Nontrivial X] [IsProper π]
    (h : (cotangent π).VBOfRank n) (d : ℕ) (hH : Big H)
    (hQ : Approximable ((power (cotangent π) d).detLine / H)) : Big (canonical π) := by
  have hb : Big ((power (cotangent π) d).detLine) := by
    simpa only [pow_one, mul_div_cancel] using hQ.big_mul_pow hH 1
  have hc : Big (canonical π ^ (d * n ^ (d-1))) := (det_power h d).big_iff.mp hb
  apply hc.of_pow
  exact Nat.pos_of_ne_zero fun he => not_big_one π (by simpa [he] using hc)

#print axioms power_rank
#print axioms det_power
#print axioms big_of_tensor_det
end Positive.Active.Deng
end
