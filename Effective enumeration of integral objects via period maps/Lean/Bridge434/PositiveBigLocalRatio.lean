import PositiveBigRatios
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry
namespace Positive
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
    {L : X.Line} {s t : X.Raw}

theorem big_local_ratio_stalk {x : X} (hs : L.RegAt x s) (ht : L.RegAt x t)
    (hu : IsUnit (s x)) :
    ∃ y : X.Os x, X.toFn x y = X.atGen t / X.atGen s ∧ y * s x = t x := by
  have hn := hs.atGen_ne_zero hu
  obtain ⟨y, hy⟩ : ∃ y : X.Os x, y * s x = t x := by
    refine ⟨t x * ↑(hu.unit⁻¹), ?_⟩
    rw [mul_assoc, show ↑(hu.unit⁻¹) * s x = 1 from hu.unit.inv_mul, mul_one]
  refine ⟨y, (eq_div_iff hn).mpr ?_, hy⟩
  apply mul_left_cancel₀ (L.coeff_ne_zero x)
  rw [mul_left_comm, ← hs.toFn, ← map_mul, hy, ht.toFn]

theorem big_local_ratio (x : X.pt K) (hs : L.Reg s) (ht : L.Reg t) (hn : x.eval s ≠ 0) :
    ∃ y : X.Os x.support, X.toFn x.support y = X.atGen t / X.atGen s ∧
      x.evalOs y = x.eval t / x.eval s := by
  have hu : IsUnit (s x.support) :=
    (isUnit_map_iff x.evalOs _).mp (isUnit_iff_ne_zero.mpr hn)
  obtain ⟨y, h, hy⟩ := big_local_ratio_stalk (hs x.support) (ht x.support) hu
  refine ⟨y, h, (eq_div_iff hn).mpr ?_⟩
  rw [x.eval_def s, x.eval_def t, ← map_mul, hy]

theorem big_local_ratio_frame (x : X.pt K) (hs : L.Reg s) (ht : L.Reg t)
    (hn : x.eval s ≠ 0) (u : X.Rawˣ) :
    ∃ y : X.Os x.support, X.toFn x.support y = X.atGen t / X.atGen s ∧
      x.evalOs y = x.eval (↑(u⁻¹) * t) / x.eval (↑(u⁻¹) * s) := by
  obtain ⟨y, hy, he⟩ := big_local_ratio x hs ht hn
  refine ⟨y, hy, ?_⟩
  rw [he, map_mul, map_mul, mul_div_mul_left _ _ ((u⁻¹).isUnit.map x.eval).ne_zero]

#print axioms big_local_ratio
#print axioms big_local_ratio_frame
end Positive

