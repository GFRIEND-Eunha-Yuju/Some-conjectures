import TestGrowth55Twist
import TestGrowthSeed55
import TestHigher52MorseGG

/-! Once a single modification works at one positive exponent t, the
Morse tail on that fixed model gives an unbounded subsequence downstairs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical Positive.Active.Deng.Higher52
namespace Positive.Active.Deng.Growth55
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 7500
set_option backward.isDefEq.respectTransparency false
attribute [local instance] IsProjective.isProper
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
variable {π : X ⟶ Sp ℂ} [Smooth π] {f : Y ⟶ X} [IsProper f]
variable [IsProjective (f ≫ π)] [Smooth (f ≫ π)]

theorem thick_of_morse {d t : ℕ} {L : X.Line} {A H : Y.Line} {a : ℤ}
    (hf : Birat f) (hy : Numerical.Pure (f ≫ π) (d+1)) (ht : 0 < t)
    (ha : A.GloballyGenerated) (hh : H.GloballyGenerated)
    (he : Eff (f.lineMap (L^t)/(A/H)))
    (h : a*(t:ℤ)^(d+1) < selfCut (f ≫ π) (d+1) A -
      (d+1:ℤ)*mixedCut (f ≫ π) d A H) : Thick π (d+1) L a := by
  have hm := morse_power hy ha hh (a := a*(t:ℤ)^(d+1)) (b := 1) one_pos
    (by rwa [one_mul]) 1
  apply frequently_atTop.mpr
  intro n
  obtain ⟨k,hn,hk⟩ := ((eventually_ge_atTop n).and
    (tendsto_natCast_atTop_atTop.eventually hm)).exists
  refine ⟨t*k,hn.trans (Nat.le_mul_of_pos_left k ht),?_⟩
  rw [one_mul,mul_one,zpow_natCast] at hk
  have hle := he.pow k
  rw [div_pow,← map_pow,← pow_mul] at hle
  have hc := hd_le_of_eff (f ≫ π) hle
  rw [hd_birat π hf] at hc
  rw [Nat.cast_mul,mul_pow,← mul_assoc]
  exact hk.trans_le (mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg _))

#print axioms thick_of_morse
end Positive.Active.Deng.Growth55
