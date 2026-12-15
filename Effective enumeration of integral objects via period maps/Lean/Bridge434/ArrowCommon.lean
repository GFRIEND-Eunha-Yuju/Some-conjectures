import ArrowPlace

open NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local OAI.NumberTheory.EffectiveVojta

namespace Q478.External

set_option synthInstance.maxSize 1200
set_option maxHeartbeats 2800000

theorem common_field_of_unramified_away :
    ∃ f : Coeff × ℕ × ℕ → Coeff, Computable f ∧
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (α : K) (c : Coeff) (d n : ℕ),
      c.Represents α → Module.finrank ℚ K ≤ n → 0 < d →
      ∃ M : IntermediateField ℚ ℂ, ∃ _ : NumberField M, IsGalois ℚ M ∧ K ≤ M ∧
        (∃ z : M, (f (c,d,n)).Represents z) ∧
        ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (incl : K ≤ L),
          Module.finrank ℚ L ≤ n →
          (letI : Algebra K L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
           ∀ q : Ideal (𝓞 L), q.IsPrime → q ≠ ⊥ → (d : 𝓞 L) ∉ q →
             q.ramificationIdx (𝓞 K) = 1) → L ≤ M := by
  obtain ⟨f, hf, h⟩ := uniform_galois_code
  refine ⟨f, hf, ?_⟩
  intro K _ α c d n hc hn hd
  obtain ⟨M, hM, hg, hk, hz, hle⟩ := h K α c d n hc hn
  refine ⟨M, hM, hg, hk, hz, ?_⟩
  intro L _ incl hl hu
  letI : Algebra K L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  apply hle L incl hl
  intro p hp ι
  apply place_e_of_ramification_one K L incl p ι
  apply hu _ (finPlace L ι).isPrime (finPlace L ι).ne_bot
  intro hm
  rw [FinPlace.natCast_mem, resPrime_finPlace] at hm
  exact hp.not_ge (Nat.le_of_dvd hd hm)

#print axioms common_field_of_unramified_away
end Q478.External
