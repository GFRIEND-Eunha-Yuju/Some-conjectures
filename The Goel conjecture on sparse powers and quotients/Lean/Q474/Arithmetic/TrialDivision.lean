import Q474.Arithmetic.TrialBox
import Q474.Arithmetic.TrialSearch
import Q474.Arithmetic.DivisionReport

/-! Deciding division from coefficient lists by a bounded set of bases and
a bounded degree. The group and its elements are proof parameters only. -/
namespace Q474.Arithmetic
open Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section
variable {K Γ : Type*} [Field K] [NumberField K] [CommGroup Γ] [UniqueProds Γ]

theorem trial_rejects_dvd (χ : Γ →* Kˣ)
    (P Q : MonoidAlgebra (Polynomial K) Γ)
    (F G : List (K × Polynomial K))
    (hf : ∀ m ≥ 1, evalTermList F m = recurrenceEval ((Units.coeHom K).comp χ) m P)
    (hg : ∀ m ≥ 1, evalTermList G m = recurrenceEval ((Units.coeHom K).comp χ) m Q)
    (x : Γ) (hx : x ∈ Q.coeff.support)
    (a : K) (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (A Y D : ℕ) (hA : 1 ≤ A) (hY : 1 ≤ Y) (hD : 0 < D)
    (ha : IsIntegral ℤ a) (haB : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ (A : ℝ))
    (hd : ∀ z ∈ P.coeff.support, IsIntegral ℤ ((D : K) * ((χ z : K) / (χ x : K))))
    (hy : ∀ z ∈ P.coeff.support, ∀ σ : K →+* ℂ, ‖σ ((χ z : K) / (χ x : K))‖ ≤ (Y : ℝ))
    (d : ℕ) (hdeg : coefficientNatDegree P ≤ d) (s : List (ℕ × K))
    (hs : Rejects F G (trialBox (List.ofFn (traceDualPower a hgen)) D
      ((minpoly ℚ a).natDegree * D * Y * A ^ (minpoly ℚ a).natDegree)) d s) : ¬ Q ∣ P := by
  rintro ⟨H,he⟩
  have hn : Q ≠ 0 := by
    intro h
    rw [h] at hx
    simp at hx
  refine rejects_excludes ((Units.coeHom K).comp χ) H F G _ d s hs
    (quotient_in_box χ P Q H he x hx a hgen A Y D hA hY hD ha haB hd hy) ?_ ?_
  · intro i _
    refine (coeff_natDegree_le H i).trans (le_trans ?_ hdeg)
    by_cases hz : H = 0
    · rw [hz, coefficientNatDegree_zero]
      exact Nat.zero_le _
    rw [he, coefficientNatDegree_mul hn hz]
    exact Nat.le_add_left _ _
  · intro m hm
    rw [hf m hm, hg m hm, he, map_mul]

def TrialResult (F G : List (K × Polynomial K)) (T : List K) (d : ℕ)
    (a : Option (List (List K × K))) : Prop :=
  (a = none ∧ ∃ s, Rejects F G T d s) ∨
    ∃ L : List (K × Polynomial K), a = some (toSeries L) ∧
      (L.map Prod.fst).Nodup ∧ (∀ z ∈ L, z.1 ≠ 0 ∧ z.2 ≠ 0) ∧
        ∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList L m

theorem effective_trial_division :
    Can (ALL (K : Type*) [Field K] [CharZero K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate K ⟶ₑ
      INPUT (F G : List (K × Polynomial K)) (T : List K) (d : ℕ),
      FIND a : Option (List (List K × K)), TrialResult F G T d a) := by
  eff_intro' K F G T d
  eff_obtain p hp := effective_trial_search K F G T d
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_cases h : ∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList p.1 m
  · eff_apply effective_check_quotient K F G p.1 <;> eff
  · eff_have : getE (reducedTerms p.1)
    · eff_apply effective_reducedTerms K p.1 <;> eff
    eff_have : getE (toSeries (reducedTerms p.1))
    · eff_apply effective_toSeries K (reducedTerms p.1) <;> eff
    eff_use some (toSeries (reducedTerms p.1))
    · eff
    · refine Or.inr ⟨_, rfl, reducedTerms_nodup _, reducedTerms_nonzero _, fun m hm => ?_⟩
      rw [reducedTerms_eval _ m hm, h m hm]
  · eff_use none
    · eff
    · exact Or.inl ⟨rfl, p.2, hp.resolve_left h⟩

end
end Q474.Arithmetic
