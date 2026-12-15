import HermiteNormal
import BoundEffective

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local OAI.NumberTheory.EffectiveVojta

namespace Q478.External

theorem uniform_galois_code :
    ∃ f : Coeff × ℕ × ℕ → Coeff, Computable f ∧
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (α : K) (c : Coeff) (b d : ℕ),
      c.Represents α → Module.finrank ℚ K ≤ d →
      ∃ M : IntermediateField ℚ ℂ, ∃ _ : NumberField M, IsGalois ℚ M ∧ K ≤ M ∧
        (∃ z : M, (f (c,b,d)).Represents z) ∧
        ∀ (L : IntermediateField ℚ ℂ) [NumberField L], K ≤ L → Module.finrank ℚ L ≤ d →
        (∀ (p : Nat.Primes), b < p.val → ∀ ι : qbar →+* Qpbar p,
          (finPlace L ι).e = (finPlace K ι).e) → L ≤ M := by
  obtain ⟨f, hf, h⟩ := field_code
  have hb : Computable (fun x : Coeff × ℕ × ℕ => Arith.inputDiscrBound x.1 + x.2.1) :=
    Primrec.nat_add.to_comp.comp (coeff_computable.comp Computable.fst) (Computable.fst.comp Computable.snd)
  refine ⟨fun x => f (Arith.inputDiscrBound x.1 + x.2.1, x.2.2),
    hf.comp (hb.pair (Computable.snd.comp Computable.snd)), ?_⟩
  intro K _ α c b d hc hd
  have hdK := Arith.discr_le_inputDiscrBound α c hc.1 hc.2
  have bound : (NumberField.discr K).natAbs ≤ Arith.inputDiscrBound c + b :=
    hdK.trans (Nat.le_add_right _ _)
  refine ⟨commonField (Arith.inputDiscrBound c + b) d, inferInstance, inferInstance,
    lift_le_common K K le_rfl _ d hd bound (fun _ _ _ => rfl), ?_, ?_⟩
  · obtain ⟨z, hz, he⟩ := h (Arith.inputDiscrBound c + b, d)
    exact ⟨z, he, hz⟩
  · intro L _ incl deg unramified
    exact lift_le_common K L incl _ d deg bound
      (fun p hp => unramified p ((Nat.le_add_left _ _).trans_lt hp))

#print axioms uniform_galois_code
end Q478.External

