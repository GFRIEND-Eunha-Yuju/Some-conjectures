import BigDiscrete

/-! # A common denominator for section ratios of mixed degrees -/

open AlgebraicGeometry OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry

namespace Positive

/-- Clear a finite family of section ratios in a single positive tensor power of `L`.
The extra factor `s₀` keeps the degree positive even for the empty family.
Nonvanishing is needed only at the evaluation point. -/
theorem common_denominator {X : Scheme.{0}} [IsIntegral X] (L : X.Line)
    {m : ℕ} (d : Fin m → ℕ) (_hd : ∀ i, 0 < d i) (s t : Fin m → X.Raw)
    (hs : ∀ i, (L ^ d i).Reg (s i)) (ht : ∀ i, (L ^ d i).Reg (t i))
    (e : ℕ) (he : 0 < e) (s₀ : X.Raw) (hs₀ : (L ^ e).Reg s₀) :
    ∃ n > 0, ∃ (b : X.Raw) (a : Fin m → X.Raw), (L ^ n).Reg b ∧
      (∀ i, (L ^ n).Reg (a i)) ∧
      ∀ x : X.pt ℂ, x.eval s₀ ≠ 0 → (∀ i, x.eval (s i) ≠ 0) →
        x.eval b ≠ 0 ∧ ∀ i, x.eval (a i) / x.eval b = x.eval (t i) / x.eval (s i) := by
  have hprod (I : Finset (Fin m)) :
      (L ^ (e + ∑ i ∈ I, d i)).Reg (s₀ * ∏ i ∈ I, s i) := by
    rw [pow_add, ← Finset.prod_pow_eq_pow_sum]
    exact hs₀.mul (reg_prod (N := fun i => L ^ d i) (f := s) fun i _ => hs i)
  refine ⟨e + ∑ i, d i, Nat.add_pos_left he _, s₀ * ∏ i, s i,
    fun i => t i * (s₀ * ∏ j ∈ Finset.univ.erase i, s j), hprod Finset.univ, ?_, ?_⟩
  · intro i
    rw [← Finset.add_sum_erase _ d (Finset.mem_univ i), add_left_comm, pow_add]
    exact (ht i).mul (hprod (Finset.univ.erase i))
  · intro x hx hxs
    have hb : x.eval (s₀ * ∏ i, s i) ≠ 0 := by
      rw [map_mul, map_prod]
      exact mul_ne_zero hx (Finset.prod_ne_zero_iff.mpr fun i _ => hxs i)
    refine ⟨hb, fun i => (div_eq_div_iff hb (hxs i)).mpr ?_⟩
    rw [← Finset.mul_prod_erase _ s (Finset.mem_univ i), mul_left_comm s₀ (s i)]
    simp only [map_mul]
    ring

#print axioms common_denominator

end Positive
