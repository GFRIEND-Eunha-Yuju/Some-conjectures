import IntEnum
import BoundEffective

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open scoped NumberField

namespace Q478.External

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1000

theorem exists_int_clear {E : Type} [Field E] [NumberField E] (x : E) :
    ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : E) * x) := by
  obtain ⟨c, hc⟩ := surjective_decodeCoeff (minpoly ℚ x)
  refine ⟨Arith.codeDenominator c, Arith.codeDenominator_pos c, ?_⟩
  have ht : IsIntegral ℤ ((Arith.codeDenominator c : ℚ) • x) := by
    apply Arith.scaled_generator_integral
    rw [← hc]
    exact Arith.codeDenominator_clears c
  simpa only [Algebra.smul_def, map_natCast] using ht

theorem exists_int_clear_list {E : Type} [Field E] [NumberField E] (l : List E) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ l, IsIntegral ℤ ((d : E) * x) := by
  induction l with
  | nil => exact ⟨1, Nat.zero_lt_one, by simp⟩
  | cons x l ih =>
    obtain ⟨d, hd, hx⟩ := exists_int_clear x
    obtain ⟨m, hm, hl⟩ := ih
    refine ⟨d*m, Nat.mul_pos hd hm, ?_⟩
    intro y hy
    rw [Nat.cast_mul]
    rcases List.mem_cons.mp hy with rfl | h
    · rw [mul_comm (d : E), mul_assoc]
      exact (isIntegral_natCast m).mul hx
    · rw [mul_assoc]
      exact (isIntegral_natCast d).mul (hl y h)

theorem can_int_clear_list :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E], INPUT l : List E,
      FIND d : ℕ, 0 < d ∧ ∀ x ∈ l, IsIntegral ℤ ((d : E) * x)) := by
  eff_intro E _ l
  eff_search
  · exact exists_int_clear_list l
  · eff
  · eff

#print axioms can_int_clear_list

end Q478.External
