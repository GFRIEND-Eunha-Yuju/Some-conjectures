import OAI.NumberTheory.Vojta.Geometry.Numerical.RationalEffectivity
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree
import OAI.NumberTheory.Vojta.Geometry.Numerical.PositiveFunctionals
import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
import Mathlib

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive
set_option maxHeartbeats 1600000
variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) [IsProjective π] [IsIntegral X] [Smooth π] [Nontrivial X]
include π

theorem big_of_pseudoeffective_sub {K H : X.Line} {c : ℝ}
    (hH : Big H) (hc : 0 < c)
    (h : numClass K - c • numClass H ∈ pseudoeffective X) : Big K := by
  by_contra hn
  obtain ⟨F,hF,hK,hpos⟩ := separator π hH hn
  have he := hpos _ h
  rw [map_sub,map_smul,hF,smul_eq_mul,mul_one] at he
  exact hc.not_ge ((sub_nonneg.mp he).trans hK)

theorem big_of_boundary_bounds {K B A D : X.Line} {a : ℝ} {n m : ℕ}
    (hA : Big (A ^ n / D)) (hB : Eff B) (ha : 0 < a)
    (hm : (n : ℝ) < (m : ℝ) * a)
    (hlog : numClass K + numClass B - a • numClass A ∈ pseudoeffective X)
    (hram : numClass D - (m : ℝ) • numClass B ∈ pseudoeffective X) : Big K := by
  by_contra hn
  obtain ⟨F,hF,hK,hpos⟩ := separator π hA hn
  have hb := hpos _ (mem_of_eff_smul B hB 1 zero_le_one)
  rw [one_smul] at hb
  have hl := hpos _ hlog
  have hr := hpos _ hram
  rw [map_sub,map_add,map_smul,smul_eq_mul] at hl
  rw [map_sub,map_smul,smul_eq_mul] at hr
  rw [numClass_div π,numClass_pow π,← Nat.cast_smul_eq_nsmul ℝ,
    map_sub,map_smul,smul_eq_mul] at hF
  have hp : 0 < F (numClass A) := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) h
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hb
    linarith
  have hmul := mul_le_mul_of_nonneg_left
    (show a * F (numClass A) ≤ F (numClass B) by linarith) (Nat.cast_nonneg (α := ℝ) m)
  linarith [mul_lt_mul_of_pos_right hm hp]

#print axioms big_of_pseudoeffective_sub
#print axioms big_of_boundary_bounds
end Positive
