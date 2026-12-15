import BadPrimeEff
import BadPrimeEval
import BadPrimeRam
import BadPrimeRing
import BadPrimeNorm
import BadPrimeInt

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 1200000

theorem badPrime_integral {E : Type} [Field E] [NumberField E]
    (α : E) (c : Coeff) (hc : c.Represents α) (l : List Coeff)
    (p : Nat.Primes) (hp : badBound (c,l) < p.val) (φ : E →+* Qpbar p)
    (a : Coeff) (ha : a ∈ l) : ‖φ (a.eval α)‖ ≤ 1 := by
  let s := (badRing p).comap φ
  have hinv : ∀ n : ℕ, n < p.val → (n : E)⁻¹ ∈ s := by
    intro n hn
    change ‖φ ((n : E)⁻¹)‖ ≤ 1
    rw [map_inv₀, map_natCast]
    exact bad_nat_norm p n hn
  have hd : Arith.codeDenominator c < p.val :=
    lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) hp
  have hi : IsIntegral ℤ ((Arith.codeDenominator c : E) * α) := by
    have ht : IsIntegral ℤ ((Arith.codeDenominator c : ℚ) • α) := by
      apply Arith.scaled_generator_integral
      rw [← hc.1]
      exact Arith.codeDenominator_clears c
    simpa only [Algebra.smul_def, map_natCast] using ht
  have hs : (Arith.codeDenominator c : E) * α ∈ s := by
    let ψ : E →ₐ[ℤ] Qpbar p := { φ with commutes' := fun n => by simp }
    exact bad_int_norm p _ (hi.map ψ)
  have hn : (Arith.codeDenominator c : E) ≠ 0 := by
    exact_mod_cast (Arith.codeDenominator_pos c).ne'
  have hα : α ∈ s := by
    simpa only [inv_mul_cancel_left₀ hn] using s.mul_mem (hinv _ hd) hs
  exact bad_eval s p.val hinv α hα a ((badBound_member c l a ha).trans_lt hp)

theorem badPrime_effective :
    ∃ f : Coeff × List Coeff → ℕ, Computable f ∧
      ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (α : E) (c : Coeff),
        c.Represents α → ∀ (l : List Coeff) (p : Nat.Primes), f (c,l) < p.val →
        (∀ ι : qbar →+* Qpbar p, (finPlace E ι).e = 1) ∧
        ∀ (φ : E →+* Qpbar p) (a : Coeff), a ∈ l → ‖φ (a.eval α)‖ ≤ 1 := by
  refine ⟨badBound, badBound_computable, ?_⟩
  intro E _ α c hc l p hp
  have hd : Arith.inputDiscrBound c < p.val :=
    lt_of_le_of_lt ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hp
  exact ⟨finPlace_e_eq_one_of_discr_lt E p
    ((Arith.discr_le_inputDiscrBound α c hc.1 hc.2).trans_lt hd),
    badPrime_integral α c hc l p hp⟩

#print axioms badPrime_integral
#print axioms badPrime_effective

end Q478.External
