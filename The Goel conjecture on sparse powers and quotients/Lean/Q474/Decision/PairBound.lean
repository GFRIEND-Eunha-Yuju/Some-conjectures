import Q474.Decision.ContentTransfer
import Q474.Arithmetic.HadamardBound

namespace Q474.Decision.FieldCode

open Q474.Arithmetic Q474.Arithmetic.StackField OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {k : ℕ}

theorem basisCharacter_value (y : Fin k → Kˣ) (b : Multiplicative (Fin k → ℤ)) :
    (Units.coeHom K).comp (basisCharacter y) b = ∏ i, (y i : K) ^ b.toAdd i := by
  change ((groupWord y b.toAdd : Kˣ) : K) = _
  simp only [groupWord, Units.coe_prod, Units.val_zpow_eq_zpow_val]

set_option maxHeartbeats 1400000 in
theorem nondivision_of_coordinates (S : Set (FinPlace K)) (hS : S.Finite)
    (y : Fin k → Kˣ) (hi : Function.Injective (basisCharacter y))
    (hind : ∀ z : Fin k → ℤ, z ≠ 0 → Function.Injective
      (fun m : ℕ => (∏ i, (y i : K) ^ z i) ^ m))
    (F G : List (K × Polynomial K)) (hd : (G.map Prod.fst).Nodup)
    (hn : ∀ z ∈ G, z.1 ≠ 0 ∧ z.2 ≠ 0)
    (P Q : MonoidAlgebra (Polynomial K) (Multiplicative (Fin k → ℤ)))
    (hf : ∀ m ≥ 1, evalTermList F m =
      recurrenceEval ((Units.coeHom K).comp (basisCharacter y)) m P)
    (he : ∀ m ≥ 1, evalTermList G m =
      recurrenceEval ((Units.coeHom K).comp (basisCharacter y)) m Q) :
    ∃ M : ℕ, 1 ≤ M ∧ NondivisionBound S F G M := by
  classical
  by_cases hG : G = []
  · refine ⟨1, le_rfl, fun _ m h _ => ?_⟩
    exact (h (by rw [hG]; rfl)).elim
  by_cases hQ : Q = 0
  · refine ⟨1, le_rfl, fun _ m h _ => lt_of_not_ge fun hm => ?_⟩
    exact h (by rw [he m hm, hQ, map_zero])
  let := Classical.arbitrary (NormalizedGCDMonoid (Polynomial K))
  have hχ : Function.Injective ((Units.coeHom K).comp (basisCharacter y)) :=
    fun _ _ heq => hi (Units.ext heq)
  rcases hadamard_content_bound (fun i => (y i : K)) (fun i => (y i).ne_zero)
    hind _ (basisCharacter_value y) hχ S hS P Q hQ with ⟨H,hH⟩ | ⟨M,hM⟩
  · exact ⟨1, le_rfl, fun h => (h
      (content_to_multiplier (basisCharacter y) hG hd hn hf he H hH)).elim⟩
  refine ⟨max 1 M, le_max_left _ _, fun _ m hm hx => ?_⟩
  by_cases hm' : 1 ≤ m
  · rw [he m hm'] at hm
    rw [hf m hm', he m hm'] at hx
    exact (hM m hm hx).trans_le (le_max_right _ _)
  · exact (lt_of_not_ge hm').trans_le (le_max_left _ _)

set_option maxHeartbeats 1600000 in
theorem pair_nondivision_bound {input : QuotientInput} (p : CodedPair.{0} input)
    (S : Set (FinPlace p.K)) (hS : S.Finite) (r : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ NondivisionBound S (clearedTerms (decodedTerms p.F) 1 r)
        (clearedTerms (decodedTerms p.G) 1 r) M := by
  obtain ⟨u,F,hF,hf0,hf⟩ := positive_series p.hf
  obtain ⟨v,G,hG,hg0,hg⟩ := positive_series p.hg
  obtain ⟨t,_,k,y,_,hi,hind,h⟩ := pairCoordinates_correct
    (u := (input.1,input.2.1,u,v)) p.hgen p.ha p.hr hF hG hf0 hg0
  let w := autoStep input.1 1
  have hw : 0 < w := (autoStep_spec p.hgen p.hr Nat.zero_lt_one).1
  have he (X : List (List p.K × p.K)) (m : ℕ) (hm : 1 ≤ m) :
      evalTermList (clearedTerms (decodedTerms X) 1 r) m = seriesValue X (w * m + r) := by
    rw [clearedTerms_eval _ _ _ _ hm, decodedTerms_eval]
    unfold w
    rw [automatic_step_eq p.hgen p.hr]
  have hpos (m : ℕ) (hm : 1 ≤ m) : 0 < w * m + r :=
    Nat.add_pos_left (Nat.mul_pos hw hm) _
  refine nondivision_of_coordinates S hS y hi hind _ _ (reducedTerms_nodup _)
    (reducedTerms_nonzero _)
    (codedMerge k w r t.1.1 (t.2.take F.length) F hf0)
    (codedMerge k w r t.1.1 (t.2.drop F.length) G hg0) ?_ ?_
  · intro m hm
    exact (he p.F m hm).trans ((hf _ (hpos m hm)).trans (h r m).1.symm)
  · intro m hm
    exact (he p.G m hm).trans ((hg _ (hpos m hm)).trans (h r m).2.symm)

end Q474.Decision.FieldCode
