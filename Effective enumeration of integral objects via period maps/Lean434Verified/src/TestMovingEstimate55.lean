import TestMovingEstimate55Cap

/-! One integral Morse step. The moving sign is used before estimating either
error term, so no generatedness or effective upper bound for Q is required. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {d n t r : ℕ} {A B P Q U : X.Line}
variable [IsIntegral X] [IsProjective π] [Smooth π]

/-- Move the last entry from Q to P before applying the size bound. -/
theorem mixedCut_pow_le_of_moving (hp : Numerical.Pure π (d+1)) (hA : A.GloballyGenerated)
    (hm : SatSingular.NonpositiveOnMoving X (Q/P)) (s : ℕ) :
    mixedCut π d A (Q^s) ≤ (s:ℤ)*mixedCut π d A P := by
  have e (L : X.Line) : mixedCut π d A L = cutInt π (L::List.replicate d A) := by
    simpa only [mixedCut,List.append_nil] using
      (cutInt_front_block hp (m := d) (xs := []) rfl A L).symm
  have h := mixedCut_nonpos_of_moving hp hA hm
  rw [e,cutInt_div hp (List.length_replicate ..),sub_nonpos] at h
  rw [e,cutInt_pow hp (List.length_replicate ..),e]
  exact mul_le_mul_of_nonneg_left h (Int.natCast_nonneg s)

private theorem estimate_arith (d t r : ℕ) (k : ℤ) {a b x y w v : ℤ}
    (hlo : (d+2:ℤ)*t*y ≤ a-b) (hinc : x-y ≤ (d+1:ℤ)*t*(k^d*v))
    (hcap : x ≤ k^(d+1)*v) (hw : w ≤ (t+r:ℤ)*x) :
    a-(d+2:ℤ)*w ≥ b-(d+2:ℤ)*((d+1:ℤ)*t*t*k^d + r*k^(d+1))*v := by
  have ht := mul_le_mul_of_nonneg_left hinc (show (0:ℤ) ≤ (d+2:ℤ)*t by positivity)
  have hr := mul_le_mul_of_nonneg_left hcap (show (0:ℤ) ≤ (d+2:ℤ)*r by positivity)
  have hq := mul_le_mul_of_nonneg_left hw (show (0:ℤ) ≤ (d+2:ℤ) by positivity)
  linarith only [hlo,ht,hr,hq]

/-- Uniform integer bound in dimension `d+2`, including `d=0`. The variation of
`B^(d+2)` pays for the linear term at B; only a quadratic error and the extra
`r` copies remain. No strict positivity of `n` or `t` is necessary. -/
theorem moving_estimate (hp : Numerical.Pure π (d+2))
    (hB : B.GloballyGenerated) (hP : P.GloballyGenerated) (hU : U.GloballyGenerated)
    (hBnd : Eff (U^(n*t)/B)) (hPnd : Eff (U/P))
    (hm : SatSingular.NonpositiveOnMoving X (Q/P)) :
    selfCut π (d+2) (B * P^t) - (d+2:ℤ)*mixedCut π (d+1) (B * P^t) (Q^(t+r)) ≥
      selfCut π (d+2) B - (d+2:ℤ) *
        ((d+1:ℤ)*t*t*((n+1:ℤ)*t)^d + r*((n+1:ℤ)*t)^(d+1)) * selfCut π (d+2) U := by
  have hA := hB.mul (hP.pow t)
  have ha := perturb_eff_bound hBnd hPnd
  have h₂ := cutInt_two_blocks_le hp d 2 rfl hA hP hU ha hPnd
  have h₁ := cutInt_two_blocks_le hp (d+1) 1 rfl hA hP hU ha hPnd
  have hlo := (cutInt_block_bounds hp hB hP t (d+1) [] rfl (by simp)).1
  rw [cutInt_front_block hp (m := d+1) (xs := []) rfl B P] at hlo
  simp only [List.append_nil,show ((d+1:ℕ):ℤ)+1 = (d:ℤ)+2 by omega] at hlo
  have hinc := (cutInt_block_bounds hp hB hP t d [P] rfl (by simpa using hP)).2
  rw [cutInt_front_block hp (m := d) (xs := [P]) rfl (B*P^t) P] at hinc
  have hw := mixedCut_pow_le_of_moving hp hA hm (t+r)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h₂ h₁ hw
  refine estimate_arith d t r ((n+1:ℤ)*t) (x := mixedCut π (d+1) (B*P^t) P)
    (y := mixedCut π (d+1) B P) hlo ?_ h₁ hw
  exact hinc.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

#check moving_estimate
#print axioms mixedCut_pow_le_of_moving
#print axioms moving_estimate
end Positive.Active.Deng.Higher52
end
