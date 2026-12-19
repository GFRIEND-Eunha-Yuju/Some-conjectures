import TestGrowth55Iterate

/-! Duality for the actual moving tests. For a positive functional on S,
repeated division by S eventually makes the functional negative on a big line. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.Deng.SatSingular
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 9000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] IsProjective.isProper
variable {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π]
variable {S : X.Line}

include π in
theorem NonpositiveOnMoving.dual_pseudoeffective (hm : NonpositiveOnMoving X S) :
    numClass S⁻¹ ∈ pseudoeffective X := by
  by_contra hn
  have hd := hm.three_le_of_not_pseudoeffective π hn
  have hx : 0 < topologicalKrullDim X := lt_of_lt_of_le (by norm_num) hd
  apply hn
  apply DualCurve45.mem_of_dual_nonneg_of_dim_pos π hx
  intro F hF
  rw [← one_div S, numClass_div π, numClass_one π, map_sub, map_zero, sub_nonneg]
  by_contra! hs
  rw [← Volume.coe_dim π] at hd
  have hd' : 3 ≤ Volume.dim X := by exact_mod_cast hd
  obtain ⟨d,h⟩ : ∃ d : ℕ, Volume.dim X = d+2 := ⟨Volume.dim X - 2, by omega⟩
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  have ht (n : ℕ) : Big (A / S^n) := by
    induction n with
    | zero => rw [pow_zero,div_one]; exact (ample_of_very ha).big
    | succ n ih => rw [pow_succ,← div_div]; exact Growth55.big_div_of_moving π h hm ih
  obtain ⟨n,hn⟩ := exists_nat_gt (F (numClass A) / F (numClass S))
  obtain ⟨m,hm,he⟩ := (ht n).qEff
  have hg := hF _ (mem_of_eff_smul _ he 1 zero_le_one)
  rw [one_smul,numClass_pow π,map_nsmul,nsmul_eq_mul] at hg
  have hp := nonneg_of_mul_nonneg_right hg (show (0:ℝ) < m by exact_mod_cast hm)
  rw [numClass_div π, numClass_pow π, map_sub, map_nsmul, nsmul_eq_mul] at hp
  exact ((div_lt_iff₀ hs).mp hn).not_ge (sub_nonneg.mp hp)

#print axioms NonpositiveOnMoving.dual_pseudoeffective
end Positive.Active.Deng.SatSingular
end
