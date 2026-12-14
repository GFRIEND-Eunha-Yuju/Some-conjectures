import Q474.Decision.PairCuts
import Q474.Decision.MultiplierTransfer

/-! The quotient alternative directly on polynomial-exponential lists,
including repeated roots in both input recurrences. -/
namespace Q474.Decision.FieldCode
open Q474.Arithmetic Q474.Arithmetic.StackField OAI.NumberTheory.Transcendence.Arith
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

theorem decoded_toSeries (F : List (K × Polynomial K)) : decodedTerms (toSeries F) = F := by
  let : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  have aux (P : Polynomial K) :
      listPolynomial (coefficients P.coeff (P.natDegree + 1)) = P := by
    apply Polynomial.funext
    intro x
    rw [listPolynomial_eval, horner_eval]
  induction F with
  | nil => rfl
  | cons z F ih =>
    change (z.1,listPolynomial (coefficients z.2.coeff (z.2.natDegree + 1))) ::
      decodedTerms (toSeries F) = z :: F
    rw [aux, ih]

theorem general_cuts (S : Set (FinPlace K)) (hS : S.Finite) (F G : List (K × Polynomial K)) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ r < torsionStep (Module.finrank ℚ K) 1,
      NondivisionBound S (clearedTerms F 1 r) (clearedTerms G 1 r) M ∧
      (clearedTerms G 1 r ≠ [] → ∀ m ≥ M, evalTermList (clearedTerms G 1 r) m ≠ 0) := by
  obtain ⟨a,_,input,hgen,ha,_,_,hr,_,hf,hg⟩ := quotient_coverage S hS (toSeries F) (toSeries G)
  let p : CodedPair.{0} input :=
    { K := K, a := a, F := toSeries F, G := toSeries G, hgen := hgen, ha := ha,
      hr := hr, hf := hf, hg := hg }
  obtain ⟨M,hM,h⟩ := pair_cuts p S hS
  refine ⟨M,hM,?_⟩
  change ∀ r < autoStep input.1 1,
    NondivisionBound S (clearedTerms (decodedTerms (toSeries F)) 1 r)
      (clearedTerms (decodedTerms (toSeries G)) 1 r) M ∧
    (clearedTerms (decodedTerms (toSeries G)) 1 r ≠ [] → ∀ m ≥ M,
      evalTermList (clearedTerms (decodedTerms (toSeries G)) 1 r) m ≠ 0) at h
  rwa [automatic_step_eq hgen hr, decoded_toSeries, decoded_toSeries] at h

theorem general_progressions (S : Set (FinPlace K)) (hS : S.Finite)
    (F G : List (K × Polynomial K)) (hF : ∀ z ∈ F, z.1 ≠ 0) (hG : ∀ z ∈ G, z.1 ≠ 0) :
    let w := torsionStep (Module.finrank ℚ K) 1
    ∃ M : ℕ, 1 ≤ M ∧ ∀ r < w,
      (∀ m, evalTermList G (w*m+r) = 0) ∨
      ((∀ m ≥ M, evalTermList G (w*m+r) ≠ 0) ∧
        (((¬ ∃ q : Polynomial K, q ≠ 0 ∧ HasMultiplier (clearedTerms F 1 r) (clearedTerms G 1 r) q) ∧
          ∀ m, evalTermList G (w*m+r) ≠ 0 →
            evalTermList F (w*m+r) / evalTermList G (w*m+r) ∈ S.integer K → m < M) ∨
         (∀ z ∈ clearedTerms G 1 r, ∃ L : List (K × Polynomial K),
          (∀ x ∈ L, x.1 ≠ 0 ∧ x.2.natDegree ≤ termDegree F) ∧
          ∀ m : ℕ, z.2.eval (m : K) * evalTermList F (w*m+r) =
            evalTermList G (w*m+r) * evalTermList L m))) := by
  obtain ⟨M,hM,hcuts⟩ := general_cuts S hS F G
  refine ⟨M,hM,fun r hr => ?_⟩
  have heG := cleared_all G hG 1 r
  have heF := cleared_all F hF 1 r
  by_cases h : clearedTerms G 1 r = []
  · exact Or.inl fun m => by rw [← heG m,h]; rfl
  obtain ⟨hb,hn⟩ := hcuts r hr
  refine Or.inr ⟨fun m hm => by rw [← heG m]; exact hn h m hm,?_⟩
  obtain ⟨hiff,hp⟩ := cleared_multiplier_test F G 1 r h
  by_cases hx : HasMultiplier (clearedTerms F 1 r) (clearedTerms G 1 r)
      (monicContent (clearedTerms G 1 r))
  · right
    intro z hz
    obtain ⟨L,hL,he⟩ := hp hx z hz
    refine ⟨L, fun x hmem => ⟨(hL x hmem).1,(hL x hmem).2.trans (cleared_degree F 1 r)⟩,
      fun m => ?_⟩
    rw [← heF m, ← heG m]
    exact he m
  · left
    refine ⟨mt hiff.mp hx,fun m => ?_⟩
    rw [← heF m, ← heG m]
    exact hb hx m

end Q474.Decision.FieldCode
