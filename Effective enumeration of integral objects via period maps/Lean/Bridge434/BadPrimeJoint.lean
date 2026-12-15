import BadPrimeList
import HermiteUniform

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 1200000

/-- Include the pre-existing exceptional primes in the cutoff. -/
noncomputable def badPrimeJointBound (x : List (Coeff × List Coeff) × ℕ) : ℕ :=
  badPrimeListBound x.1 + x.2

theorem badPrimeJointBound_computable : Computable badPrimeJointBound :=
  Primrec.nat_add.to_comp.comp (badPrimeListBound_computable.comp Computable.fst) Computable.snd

theorem badPrimeJoint_correct (l : List (Coeff × List Coeff)) (b : ℕ)
    (p : Nat.Primes) (hp : badPrimeJointBound (l,b) < p.val)
    (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E] (incl : K ≤ E)
    (α : E) (c : Coeff) (hc : c.Represents α) (values : List Coeff) (ha : (c,values) ∈ l) :
    b < p.val ∧ (∀ ι : qbar →+* Qpbar p, (finPlace E ι).e = (finPlace K ι).e) ∧
    ∀ (φ : E →+* Qpbar p) (a : Coeff), a ∈ values → ‖φ (a.eval α)‖ ≤ 1 := by
  change badPrimeListBound l + b < p.val at hp
  exact ⟨(Nat.le_add_left _ _).trans_lt hp,
    badPrimeList_correct l p ((Nat.le_add_right _ _).trans_lt hp) K E incl α c hc values ha⟩

theorem badPrimeJoint_uniform :
    ∃ f : Coeff × (List (Coeff × List Coeff) × ℕ) × ℕ → Coeff, Computable f ∧
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (α : K) (c : Coeff)
      (x : List (Coeff × List Coeff) × ℕ) (d : ℕ),
      c.Represents α → Module.finrank ℚ K ≤ d →
      ∃ M : IntermediateField ℚ ℂ, ∃ _ : NumberField M, IsGalois ℚ M ∧ K ≤ M ∧
        (∃ z : M, (f (c,x,d)).Represents z) ∧
        ∀ (L : IntermediateField ℚ ℂ) [NumberField L], K ≤ L → Module.finrank ℚ L ≤ d →
        (∀ (p : Nat.Primes), badPrimeJointBound x < p.val → ∀ ι : qbar →+* Qpbar p,
          (finPlace L ι).e = (finPlace K ι).e) → L ≤ M := by
  obtain ⟨f, hf, h⟩ := uniform_galois_code
  refine ⟨fun y => f (y.1, badPrimeJointBound y.2.1, y.2.2),
    hf.comp (Computable.fst.pair
      ((badPrimeJointBound_computable.comp (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd))), ?_⟩
  intro K _ α c x d hc hd
  exact h K α c (badPrimeJointBound x) d hc hd

#print axioms badPrimeJointBound_computable
#print axioms badPrimeJoint_correct
#print axioms badPrimeJoint_uniform
end Q478.External
