import HermiteCommon

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local

namespace Q478.External

noncomputable def badRing (p : Nat.Primes) : Subring (Qpbar p) where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  neg_mem' {x} hx := by
    change ‖-x‖ ≤ 1
    rw [norm_neg]
    exact hx
  mul_mem' {x y} hx hy := by
    change ‖x * y‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg y) hy

theorem mem_badRing {p : Nat.Primes} {x : Qpbar p} :
    x ∈ badRing p ↔ ‖x‖ ≤ 1 := Iff.rfl

end Q478.External
