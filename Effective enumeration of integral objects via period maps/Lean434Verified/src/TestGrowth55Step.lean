import TestGrowth55Cost
import TestGrowth55Descend
import TestMovingEstimate55
import TestLinearPull55
import TestMovingPull46

/-! One step along the segment. The exponent r is fixed before choosing t;
only then is the linear system resolved. All comparisons use this same model. -/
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
variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp ℂ} [IsProjective π] [Smooth π]
variable {d N : ℕ} {L P Q U : X.Line} {a : ℤ}

theorem thick_step (hdim : Volume.dim X = d+2)
    (hp : P.GloballyGenerated) (hq : Q.GloballyGenerated) (hb : Big Q)
    (hu : U.IsVeryAmple π) (hup : Eff (U/P)) (huq : Eff (U/Q))
    (hm : SatSingular.NonpositiveOnMoving X (Q/P)) (hl : Eff (U^N/L))
    (ha : stepCost d N (selfCut π (d+2) U) < a) (h : Thick π (d+2) L a) :
    Thick π (d+2) (L/(Q/P)) (a - stepCost d N (selfCut π (d+2) U)) := by
  have hx := pure_dim π hdim
  have hH := LinearPull55.selfCut_nonneg hx hu
  have ha' := (stepCost_nonneg d N hH).trans_lt ha
  obtain ⟨r,hr,hmodel⟩ := approximation π hb hq hdim
  obtain ⟨t,ht,hlarge⟩ := frequently_atTop.mp h (r + r*(N+2)^(d+1))
  have ht' : 0 < t := by omega
  have he : Eff (L^t) := by
    apply (eff_iff_hd π).mpr
    apply pos_of_mul_pos_right _ (Int.natCast_nonneg (d+2).factorial)
    exact lt_trans (by positivity) hlarge
  obtain ⟨Y,f,hy,B,sm,py,pf,hf,hdY,gB,hB,hcut⟩ := hmodel (L^t) he
  have := hf.isDominant
  have hmov := hm.pullback_birat π f hf
  rw [map_div] at hmov
  have hup' := hup.pull f
  rw [map_div] at hup'
  have hbound := upstairs_le hu.globallyGenerated hl huq (show r ≤ t by omega) hB
  have hest := moving_estimate hdY gB (hp.pull f) (hu.globallyGenerated.pull f)
    hbound hup' hmov (r := r)
  have hcost := error_le hH (LinearPull55.selfCut_pull_le f hf hx hdY hu)
    (show r*(N+2)^(d+1) ≤ t by omega)
  refine thick_of_morse hf hdY ht' (gB.mul ((hp.pull f).pow t))
    ((hq.pull f).pow (t+r)) (output_eff (P := P) f hB) ?_
  rw [show ((d+1:ℕ):ℤ)+1 = (d:ℤ)+2 by omega, sub_mul]
  refine lt_of_lt_of_le ?_ hest
  have hstrict := hlarge.trans_le hcut
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_lt_add_of_lt_of_le hstrict (neg_le_neg hcost)

#print axioms thick_step
end Positive.Active.Deng.Growth55
