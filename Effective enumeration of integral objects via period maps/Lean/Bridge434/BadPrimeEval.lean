import BoundEffective

open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

theorem bad_eval {F : Type} [Field F] (s : Subring F) (p : ℕ)
    (h : ∀ n : ℕ, n < p → (n : F)⁻¹ ∈ s) (α : F) (ha : α ∈ s)
    (c : Coeff) (hc : Arith.codeDenominator c < p) : c.eval α ∈ s := by
  induction c with
  | nil => exact s.zero_mem
  | cons a l ih =>
    change max 1 a.2 * Arith.codeDenominator l < p at hc
    have hd : a.2 < p := lt_of_le_of_lt ((le_max_right 1 a.2).trans
      (Nat.le_mul_of_pos_right _ (Arith.codeDenominator_pos l))) hc
    have hl : Arith.codeDenominator l < p := lt_of_le_of_lt
      (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 a.2))) hc
    change (a.1 : F) / (a.2 : F) + α * Coeff.eval l α ∈ s
    rw [div_eq_mul_inv]
    have hz : (a.1 : F) ∈ s := intCast_mem s a.1
    exact s.add_mem (s.mul_mem hz (h a.2 hd)) (s.mul_mem ha (ih hl))

#print axioms bad_eval

end Q478.External
