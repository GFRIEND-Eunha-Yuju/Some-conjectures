import Q474.Arithmetic.DivisionReport
import Q474.Arithmetic.HadamardClasses
import Q474.Decision.MultiClass

/-! Feed the result lists of the division algorithm directly to the
common-period algorithm. In particular no canonical ordering is assumed. -/
namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Arith Q474.Decision Q474.Decision.FieldCode
open IsDedekindDomain NumberField
variable {K Γ : Type*} [Field K] [NumberField K] [CommGroup Γ]

theorem division_class (χ : Γ →* Kˣ) (hχ : Function.Injective χ) (S : Set (FinPlace K))
    (P Q : MonoidAlgebra (Polynomial K) Γ)
    (F G : List (K × Polynomial K)) (w r M : ℕ) (hM : 1 ≤ M)
    (hf : ∀ m ≥ 1, evalTermList F (w * m + r) =
      recurrenceEval ((Units.coeHom K).comp χ) m P)
    (hg : ∀ m ≥ 1, evalTermList G (w * m + r) =
      recurrenceEval ((Units.coeHom K).comp χ) m Q)
    (hn : Q ≠ 0 → ∀ m ≥ M, recurrenceEval ((Units.coeHom K).comp χ) m Q ≠ 0)
    (hd : ¬ Q ∣ P → ∀ m, Hits ((Units.coeHom K).comp χ) S P Q m → m < M)
    (hp : Q ≠ 0 → ∀ H, P = Q * H → ∀ γ ∈ H.coeff.support, ∀ v : FinPlace K, v ∉ S →
      1 < v.valuation K (χ γ : K) →
      ∀ m, recurrenceEval ((Units.coeHom K).comp χ) m H ∈ S.integer K → m < M)
    (Hs : List (List (List K × K)))
    (hrep : ¬ Q ∣ P ∨
      ∃ L : List (K × Polynomial K), toSeries L ∈ Hs ∧ (L.map Prod.fst).Nodup ∧
        (∀ z ∈ L, z.1 ≠ 0 ∧ z.2 ≠ 0) ∧
        ∀ m ≥ 1, evalTermList (mergeProgression F w r) m =
          evalTermList (mergeProgression G w r) m * evalTermList L m) :
    (∀ m ≥ M, ¬ quotientTruth S (toSeries F) (toSeries G) (w * m + r)) ∨
      ∃ H ∈ Hs, (∀ t ∈ H, t.2 ∈ S.integer K) ∧
        ∀ m ≥ M, (quotientTruth S (toSeries F) (toSeries G) (w * m + r) ↔
          seriesValue H m ∈ S.integer K) := by
  classical
  let ψ := (Units.coeHom K).comp χ
  have he (m : ℕ) (hm : M ≤ m) :
      quotientTruth S (toSeries F) (toSeries G) (w * m + r) ↔ Hits ψ S P Q m := by
    rw [quotientTruth, toSeries_eval, toSeries_eval, hf m (hM.trans hm), hg m (hM.trans hm)]
    rfl
  by_cases hq : Q = 0
  · exact Or.inl fun m hm h => ((he m hm).mp h).1 (by rw [hq, map_zero])
  rcases hrep with h | ⟨L, hL, hdn, hne, hl⟩
  · exact Or.inl fun m hm hhit => (hd h m ((he m hm).mp hhit)).not_ge hm
  have hprod (m : ℕ) (hm : 1 ≤ m) :
      recurrenceEval ψ m P = recurrenceEval ψ m Q * evalTermList L m := by
    have h := hl m hm
    rw [mergeProgression_eval, mergeProgression_eval, hf m hm, hg m hm] at h
    exact h
  let hb := fun z hz => (hne z hz).1
  obtain ⟨H, hH⟩ := quotient_tail_descent χ hχ P Q (listAlgebra L hb) 1
    (fun m hm => by rw [listAlgebra_eval]; exact hprod m hm)
  have heval (m : ℕ) (hm : M ≤ m) :
      evalTermList L m = recurrenceEval ψ m H := by
    apply mul_left_cancel₀ (hn hq m hm)
    rw [← hprod m (hM.trans hm), hH, map_mul]
  by_cases hu : ∀ t ∈ toSeries L, t.2 ∈ S.integer K
  · right
    refine ⟨toSeries L, hL, hu, fun m hm => ?_⟩
    rw [he m hm, hits_divided ψ S hH, and_iff_right (hn hq m hm), toSeries_eval, heval m hm]
  left
  change ¬ ∀ t ∈ toSeries L, ∀ v : FinPlace K, v ∉ S → v.valuation K t.2 ≤ 1 at hu
  push Not at hu
  obtain ⟨t, ht, v, hv, hval⟩ := hu
  obtain ⟨γ, hγ, hχγ⟩ := recovered_bases χ H L hdn hne M heval t ht
  rw [← hχγ] at hval
  intro m hm hhit
  exact (hp hq H hH γ hγ v hv hval m
    ((hits_divided ψ S hH m).mp ((he m hm).mp hhit)).2).not_ge hm

end Q474.Arithmetic
