import BadPrime

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 1200000

noncomputable def badPrimeListBound (l : List (Coeff × List Coeff)) : ℕ :=
  l.foldr (fun a n => badBound a + n) 0

theorem badPrimeListBound_computable : Computable badPrimeListBound := by
  have hb := eff_iff_computable.mpr badBound_computable
  apply eff_iff_computable.mp
  unfold badPrimeListBound
  eff

theorem badPrimeListBound_member (l : List (Coeff × List Coeff))
    (a : Coeff × List Coeff) (ha : a ∈ l) : badBound a ≤ badPrimeListBound l := by
  unfold badPrimeListBound
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · exact Nat.le_add_right _ _
    · exact le_trans (ih h) (Nat.le_add_left _ _)

theorem badPrimeList_correct (l : List (Coeff × List Coeff))
    (p : Nat.Primes) (hp : badPrimeListBound l < p.val)
    (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E] (incl : K ≤ E)
    (α : E) (c : Coeff) (hc : c.Represents α) (values : List Coeff) (ha : (c,values) ∈ l) :
    (∀ ι : qbar →+* Qpbar p, (finPlace E ι).e = (finPlace K ι).e) ∧
    ∀ (φ : E →+* Qpbar p) (a : Coeff), a ∈ values → ‖φ (a.eval α)‖ ≤ 1 := by
  have hb := (badPrimeListBound_member l _ ha).trans_lt hp
  refine ⟨?_, badPrime_integral α c hc values p hb⟩
  have hd : Arith.inputDiscrBound c < p.val :=
    lt_of_le_of_lt ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hb
  intro ι
  have he := finPlace_e_eq_one_of_discr_lt E p
    ((Arith.discr_le_inputDiscrBound α c hc.1 hc.2).trans_lt hd) ι
  apply (localInertia_le_localGal_iff ι incl).mp
  intro g hg
  exact (inertia_le_localGal_iff E ι).mpr he hg.1

#print axioms badPrimeListBound_computable
#print axioms badPrimeList_correct

end Q478.External

