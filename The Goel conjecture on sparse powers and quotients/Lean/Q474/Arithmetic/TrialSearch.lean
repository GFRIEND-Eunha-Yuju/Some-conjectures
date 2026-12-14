import Q474.Arithmetic.TrialColumns

/-! Search simultaneously for an identity and a finite linear obstruction. -/
namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem effective_rejects :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (F G : List (K × Polynomial K)) (T : List K) (d : ℕ) (s : List (ℕ × K)),
      getE (Rejects F G T d s)) := by
  eff_intro' K F G T d s
  unfold Rejects sample column tailValues evalTermList
  eff

theorem search_alternative {K : Type*} [Field K]
    (F G : List (K × Polynomial K)) (T : List K) (d : ℕ) :
    ∃ p : List (K × Polynomial K) × List (ℕ × K),
      (∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList p.1 m) ∨
        Rejects F G T d p.2 := by
  by_cases h : ∃ H, ∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList H m
  · obtain ⟨H,hH⟩ := h
    exact ⟨(H,[]), Or.inl hH⟩
  obtain ⟨s,hs⟩ := rejection F G T d h
  exact ⟨([],s), Or.inr hs⟩

theorem effective_trial_search :
    Can (ALL (K : Type*) [Field K] [CharZero K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate K ⟶ₑ
      INPUT (F G : List (K × Polynomial K)) (T : List K) (d : ℕ),
      FIND p : List (K × Polynomial K) × List (ℕ × K),
        (∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList p.1 m) ∨
          Rejects F G T d p.2) := by
  eff_intro' K F G T d
  eff_search
  · exact search_alternative F G T d
  · eff
  · eff_intro p
    eff_apply can_semi_of_decide
    eff_have : getE (Rejects F G T d p.2)
    · eff_apply effective_rejects K F G T d p.2 <;> eff
    eff_have : getE (∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList p.1 m)
    · eff_apply effective_check_quotient K F G p.1 <;> eff
    eff

end
end Q474.Arithmetic
