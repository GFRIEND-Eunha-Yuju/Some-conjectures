import Q474.Arithmetic.SClassification
import Q474.Decision.QuotientReport

/-! Pass an actual divided recurrence to the common-period algorithm. -/
namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Arith Q474.Decision Q474.Decision.FieldCode
open IsDedekindDomain NumberField
variable {K Γ : Type*} [Field K] [CommGroup Γ]

noncomputable def seriesTerms (χ : Γ →* K) (P : MonoidAlgebra (Polynomial K) Γ) :
    List (List K × K) :=
  List.ofFn fun j =>
    let i := (Fintype.equivFin ↥(P.coeff.support)).symm j
    (coefficients (P.coeff i.val).coeff ((P.coeff i.val).natDegree + 1), χ i.val)

theorem seriesTerms_eval (χ : Γ →* K) (P : MonoidAlgebra (Polynomial K) Γ) (m : ℕ) :
    seriesValue (seriesTerms χ P) m = recurrenceEval χ m P := by
  let e := (Fintype.equivFin ↥(P.coeff.support)).symm
  let f := fun i : P.coeff.support => (P.coeff i.val).eval (m : K) * χ i.val ^ m
  rw [seriesValue, seriesTerms, List.map_ofFn]
  simp only [Function.comp_def, horner_eval]
  change (List.ofFn (fun j => f (e j))).sum = _
  rw [Fin.sum_ofFn, Equiv.sum_comp e f, recurrence_expansion]
  exact Finset.sum_attach P.coeff.support (fun i => (P.coeff i).eval (m : K) * χ i ^ m)

theorem seriesTerms_bases (χ : Γ →* K) (P : MonoidAlgebra (Polynomial K) Γ)
    (p : K → Prop) (h : ∀ γ ∈ P.coeff.support, p (χ γ)) :
    ∀ t ∈ seriesTerms χ P, p t.2 := by
  intro t ht
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
  exact h _ ((Fintype.equivFin ↥(P.coeff.support)).symm j).property

variable [NumberField K]

/-- Vanishing classes, failed divisibility, a genuine pole from a root of
the quotient, and an integral-root class are handled in this order. -/
theorem quotient_class (χ : Γ →* K) (S : Set (FinPlace K))
    (F G : MonoidAlgebra (Polynomial K) Γ)
    (A B : List (List K × K)) (w r M : ℕ)
    (hF : ∀ m, seriesValue A (w * m + r) = recurrenceEval χ m F)
    (hG : ∀ m, seriesValue B (w * m + r) = recurrenceEval χ m G)
    (hn : G ≠ 0 → ∀ m ≥ M, recurrenceEval χ m G ≠ 0)
    (hd : ¬ G ∣ F → ∀ m, Hits χ S F G m → m < M)
    (hp : G ≠ 0 → ∀ H, F = G * H → ∀ γ ∈ H.coeff.support, ∀ v : FinPlace K, v ∉ S →
      1 < v.valuation K (χ γ) → ∀ m, recurrenceEval χ m H ∈ S.integer K → m < M)
    (Hs : List (List (List K × K)))
    (hlist : G ≠ 0 → ∀ H, F = G * H → (∀ γ ∈ H.coeff.support, χ γ ∈ S.integer K) →
      seriesTerms χ H ∈ Hs) :
    (∀ m ≥ M, ¬ quotientTruth S A B (w * m + r)) ∨
      ∃ H ∈ Hs, (∀ t ∈ H, t.2 ∈ S.integer K) ∧
        ∀ m ≥ M, (quotientTruth S A B (w * m + r) ↔ seriesValue H m ∈ S.integer K) := by
  classical
  have he (m : ℕ) : quotientTruth S A B (w * m + r) ↔ Hits χ S F G m := by
    rw [quotientTruth, hF, hG, Hits]
  by_cases hg : G = 0
  · left
    intro m _ h
    exact ((he m).mp h).1 (by rw [hg, map_zero])
  by_cases hdv : G ∣ F
  · obtain ⟨H, hj⟩ := hdv
    by_cases hb : ∀ γ ∈ H.coeff.support, χ γ ∈ S.integer K
    · right
      refine ⟨seriesTerms χ H, hlist hg H hj hb, seriesTerms_bases χ H _ hb, ?_⟩
      intro m hm
      rw [he, hits_divided χ S hj, and_iff_right (hn hg m hm), seriesTerms_eval]
    left
    change ¬ ∀ γ ∈ H.coeff.support, ∀ v : FinPlace K, v ∉ S → v.valuation K (χ γ) ≤ 1 at hb
    push Not at hb
    obtain ⟨γ, hγ, v, hv, hval⟩ := hb
    intro m hm h
    exact (hp hg H hj γ hγ v hv hval m ((hits_divided χ S hj m).mp ((he m).mp h)).2).not_ge hm
  exact Or.inl fun m hm h => (hd hdv m ((he m).mp h)).not_ge hm

theorem no_quotient_cut (χ : Γ →* K) (hχ : Function.Injective χ)
    (S : Set (FinPlace K)) (F G a u : MonoidAlgebra (Polynomial K) Γ)
    {l : ℕ} (p : Fin l → MonoidAlgebra (Polynomial K) Γ)
    (f g : Fin l → ℕ) (hu : IsUnit u)
    (hF : F = a * ∏ j, p j ^ f j)
    (hG : G = u * ∏ j, p j ^ g j)
    (M : ℕ)
    (hcount : ∀ m ≥ M, let ev := recurrenceEval χ m
      ev a ≠ 0 ∧ ev u ≠ 0 ∧
        ∃ C : BranchCounts (𝓞 K) K l, (∀ i, C.z i = ev (p i)) ∧ (∀ i, C.z i ≠ 0) ∧
          ∀ v ∈ C.V, v ∉ S ∧ (Counter.placeOrder v K).ord (ev a) = 0 ∧
            (Counter.placeOrder v K).ord (ev u) = 0) :
    ¬ G ∣ F → ∀ m, Hits χ S F G m → m < M := by
  intro h
  have hs : MonoidAlgebra.single (1 : Γ) (1 : Polynomial K) = 1 := rfl
  rcases quotient_from_base_counts χ S F G a u 1 p f g hu hF
    (by rw [hs, one_mul]; exact hG) M (by rw [hs, one_mul]; exact hcount) with he | he
  · obtain ⟨H, hh⟩ := he
    refine (h ⟨H, recurrence_eq_of_tail χ hχ F (G * H) 0 ?_⟩).elim
    intro m _
    rw [map_mul]
    simpa only [Polynomial.eval_one, one_mul] using hh m
  exact fun m hhit => he m hhit.1 hhit.2

end Q474.Arithmetic
