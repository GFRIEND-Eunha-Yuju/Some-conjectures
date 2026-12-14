import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.ComputeDegree

/-! Complete two specified roots of a split quartic to its full factorization. -/

namespace Q474.Counter

open Polynomial

/-- Remove one occurrence of each prescribed root. The remaining multiset
has cardinality two, even when the quartic has repeated roots. -/
theorem split_monic_quartic_complete {K : Type*} [Field K] {f : K[X]}
    (hsplit : f.Splits) (hm : f.Monic) (hdeg : f.natDegree = 4)
    {a b : K} (ha : f.IsRoot a) (hb : f.IsRoot b) (hab : a ≠ b) :
    ∃ c d : K, ∀ x : K, (x - a) * (x - b) * (x - c) * (x - d) = f.eval x := by
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ((mem_roots hm.ne_zero).mpr ha)
  have hbs := (mem_roots hm.ne_zero).mpr hb
  rw [hs, Multiset.mem_cons] at hbs
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (hbs.resolve_left hab.symm)
  have hcard := hsplit.natDegree_eq_card_roots
  rw [hdeg, hs, ht, Multiset.card_cons, Multiset.card_cons] at hcard
  obtain ⟨c, d, hcd⟩ := Multiset.card_eq_two.mp (show t.card = 2 by omega)
  refine ⟨c, d, fun x => ?_⟩
  rw [hsplit.eval_eq_prod_roots_of_monic hm, hs, ht, hcd]
  simp [mul_assoc]

theorem quartic_complete {K : Type*} [Field K] [CharZero K]
    (hsplit : ((X ^ 4 + X + 1 : ℚ[X]).map (algebraMap ℚ K)).Splits)
    {a b : K} (ha : a ^ 4 + a + 1 = 0) (hb : b ^ 4 + b + 1 = 0) (hab : a ≠ b) :
    ∃ c d : K, ∀ x : K, (x - a) * (x - b) * (x - c) * (x - d) = x ^ 4 + x + 1 := by
  have hs : (X ^ 4 + X + 1 : K[X]).Splits := by
    simpa only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      using hsplit
  have hm : (X ^ 4 + X + 1 : K[X]).Monic := by monicity!
  have hdeg : (X ^ 4 + X + 1 : K[X]).natDegree = 4 := by compute_degree!
  obtain ⟨c, d, h⟩ := split_monic_quartic_complete hs hm hdeg
    (a := a) (b := b) (by simpa [Polynomial.IsRoot] using ha)
    (by simpa [Polynomial.IsRoot] using hb) hab
  exact ⟨c, d, fun x => by simpa using h x⟩

end Q474.Counter
