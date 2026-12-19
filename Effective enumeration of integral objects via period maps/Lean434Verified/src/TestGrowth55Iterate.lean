import TestGrowth55Step

/-! A single dominating line bounds the entire segment. The remaining
coefficient after i steps is N + (N-i) C. In particular, the final
coefficient is positive, even when the intersection bound is zero. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical Positive.Active.Deng.Higher52
namespace Positive.Active.Deng.Growth55
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 9000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] IsProjective.isProper
variable {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π]
variable {d : ℕ} {L S : X.Line}

include π in
theorem big_div_of_moving (hdim : Volume.dim X = d+2)
    (hm : SatSingular.NonpositiveOnMoving X S) (hL : Big L) : Big (L/S) := by
  obtain ⟨P,Q,U,rfl,hp,hq,hb,hu,hup,huq,hl,hs⟩ := dominating π S L
  let H := selfCut π (d+2) U
  have hH : 0 ≤ H := LinearPull55.selfCut_nonneg (pure_dim π hdim) hu
  obtain ⟨N,hN,seed⟩ := exists_thick_pow π hdim hL H hH
  let C := stepCost d N H
  have hc : 0 ≤ C := stepCost_nonneg d N hH
  have hn : 0 < (N:ℤ) := by exact_mod_cast hN
  have seg (i : ℕ) (hi : i ≤ N) :
      Thick π (d+2) (L^N / (Q/P)^i) ((N:ℤ) * (C+1) - i*C) := by
    induction i with
    | zero =>
      rw [pow_zero, div_one, Nat.cast_zero, zero_mul, sub_zero]
      exact seed
    | succ i ih =>
      have hi' : i ≤ N := Nat.le_of_succ_le hi
      have hgap : C < (N:ℤ) * (C+1) - i*C := by
        have hh := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ N by omega) hc
        linarith only [hh,hn]
      have h := thick_step hdim hp hq hb hu hup huq hm (segment_le hl hs hi')
        hgap (ih hi')
      rw [pow_succ, ← div_div, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact h
  have hend := seg N le_rfl
  rw [← div_pow, mul_add, mul_one, add_sub_cancel_left] at hend
  exact Big.of_pow (big_of_thick hdim hn hend) hN

#print axioms big_div_of_moving
end Positive.Active.Deng.Growth55
