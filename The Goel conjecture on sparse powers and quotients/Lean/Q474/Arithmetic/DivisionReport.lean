import Q474.Arithmetic.ListDivision
import Q474.Arithmetic.ListSupport

/-! From ordinary polynomial representatives and coefficient lists to
an actual list of distinct, nonzero quotient bases or a negative answer. -/
namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Effective Q474.Decision
noncomputable section

theorem coefficients_range {K : Type*} [Field K] (P : Polynomial K) (n : ℕ) :
    coefficients P.coeff n = (List.range n).map P.coeff := by
  induction n with
  | zero => rfl
  | succ n ih => rw [coefficients, ih, List.range_succ, List.map_append, List.map_singleton]

theorem effective_toSeries :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT L : List (K × Polynomial K), getE (toSeries L)) := by
  eff_intro' K L
  simp only [toSeries, coefficients_range]
  eff

theorem has_list_witness {K Γ : Type*} [Field K] [CommGroup Γ]
    (χ : Γ →* K) (P Q : MonoidAlgebra (Polynomial K) Γ)
    (F G : List (K × Polynomial K))
    (hf : ∀ m ≥ 1, evalTermList F m = recurrenceEval χ m P)
    (hg : ∀ m ≥ 1, evalTermList G m = recurrenceEval χ m Q)
    (hd : Q ∣ P) :
    ∃ L, ∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList L m := by
  obtain ⟨H, he⟩ := hd
  obtain ⟨L, hl⟩ := termList_exists χ H
  exact ⟨L, fun m hm => by rw [hf m hm, hg m hm, hl, he, map_mul]⟩

theorem effective_division_report :
    Can (ALL (ι K : Type*) [Field K] [CharZero K] [Fintype ι] [ERep ι] [ERep K]
      (Γ : Type*) [CommGroup Γ] (B : Module.Basis ι ℤ (Additive Γ)) (χ : Γ →* K),
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate K ⟶ₑ
      INPUT (s : List ι) (P Q : MvPolynomial (Option (Bool × ι)) K)
        (F G : List (K × Polynomial K)),
      ALL (_ : ∀ i, i ∈ s)
        (_ : ∀ m ≥ 1, evalTermList F m =
          recurrenceEval χ m (laurentEval (fun i => (B i).toMul) P))
        (_ : ∀ m ≥ 1, evalTermList G m =
          recurrenceEval χ m (laurentEval (fun i => (B i).toMul) Q)),
      FIND a : Option (List (List K × K)),
        (a = none ∧ ¬ laurentEval (fun i => (B i).toMul) Q ∣
          laurentEval (fun i => (B i).toMul) P) ∨
        ∃ H : List (K × Polynomial K), a = some (toSeries H) ∧
          (H.map Prod.fst).Nodup ∧ (∀ z ∈ H, z.1 ≠ 0 ∧ z.2 ≠ 0) ∧
          ∀ m ≥ 1, evalTermList F m = evalTermList G m * evalTermList H m) := by
  eff_intro' ι K Γ B χ s P Q F G hs hf hg
  eff_cases h : laurentEval (fun i => (B i).toMul) Q ∣ laurentEval (fun i => (B i).toMul) P
  · eff_apply effective_laurent_dvd ι K Γ B s Q P hs <;> eff
  · eff_obtain H he := effective_list_quotient K F G (has_list_witness χ _ _ F G hf hg h)
    · eff
    · eff
    · eff
    · eff
    · eff
    eff_use some (toSeries H)
    · eff_have : getE (toSeries H)
      · eff_apply effective_toSeries K H <;> eff
      eff
    · exact Or.inr ⟨H, rfl, he⟩
  · eff_use none
    · eff
    · exact Or.inl ⟨rfl,h⟩

end
end Q474.Arithmetic
