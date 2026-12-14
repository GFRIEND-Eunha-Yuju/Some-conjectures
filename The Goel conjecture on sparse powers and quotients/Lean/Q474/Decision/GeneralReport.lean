import Q474.Decision.MergedOutputs
import Q474.Decision.PairCuts

namespace Q474.Decision.FieldCode

open Q474.Arithmetic Q474.Arithmetic.StackField NumberField IsDedekindDomain
variable {input : QuotientInput} {p : CodedPair.{0} input}

theorem merged_rejection {r : ℕ} {v : MergedOutput} (h : MergedResult p r v)
    (ht : v.1 ≠ 2) : ∃ c : ContentCode, EncodedContent p r c ∧ c.1 ≠ 2 := by
  rcases h with ⟨hg,rfl⟩ | ⟨hg,⟨rfl,hn⟩ | ⟨he,_⟩⟩
  · exact ⟨(0,[]),⟨[],.nil,Or.inl ⟨hg,rfl⟩⟩,by decide⟩
  · let G := clearedTerms (decodedTerms p.G) 1 r
    obtain ⟨code,hcode⟩ := series_coverage (coverage p.a p.hgen) (toSeries [(1,monicContent G)])
    have hm := mt (cleared_multiplier_test (decodedTerms p.F) (decodedTerms p.G) 1 r hg).1.mpr hn
    exact ⟨(1,code),⟨_,hcode,Or.inr ⟨hg,Or.inl ⟨hm,rfl⟩⟩⟩,(by decide : (1 : ℕ) ≠ 2)⟩
  · exact (ht he).elim

theorem merged_bound {z : 𝓞 p.K} (hz : Represents p.a input.2.1 (z : p.K))
    (hz0 : z ≠ 0) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ r < autoStep input.1 1, ∀ v : MergedOutput, MergedResult p r v →
      (v.1 ≠ 2 → ∃ l, rejectedList (input,r,M) = Part.some l ∧
        ∀ m, m ∈ l ↔ quotientTruth (placeSupport z) p.F p.G (autoStep input.1 1 * m + r)) ∧
      (∀ m ≥ M, quotientTruth (placeSupport z) p.F p.G (autoStep input.1 1 * m + r) →
        v.1 = 2) ∧
      (v.1 = 2 → ∀ m ≥ M, seriesValue p.G (autoStep input.1 1 * m + r) ≠ 0) := by
  obtain ⟨M,hM,h⟩ := pair_cuts p (placeSupport z) (placeSupport_finite hz0)
  refine ⟨M,hM,fun r hr v hv => ?_⟩
  have he (X : List (List p.K × p.K)) (m : ℕ) (hm : M ≤ m) :
      seriesValue X (autoStep input.1 1 * m + r) =
        evalTermList (clearedTerms (decodedTerms X) 1 r) m := by
    rw [clearedTerms_eval _ _ _ _ (hM.trans hm), decodedTerms_eval, automatic_step_eq p.hgen p.hr]
  refine ⟨?_,?_,?_⟩
  · intro ht
    obtain ⟨c,hc,hn⟩ := merged_rejection hv ht
    exact rejectedList_correct p z hz r M hM hc hn (h r hr).1
  · intro m hm hx
    rw [quotientTruth, he _ m hm, he _ m hm] at hx
    rcases hv with ⟨hg,_⟩ | ⟨hg,⟨_,hn⟩ | ⟨ht,_⟩⟩
    · exact (hx.1 (by rw [hg]; rfl)).elim
    · have hnot := mt (cleared_multiplier_test (decodedTerms p.F) (decodedTerms p.G) 1 r hg).1.mpr hn
      exact ((h r hr).1 hnot m hx.1 hx.2).not_ge hm |>.elim
    · exact ht
  · intro ht m hm
    rcases hv with ⟨_,rfl⟩ | ⟨hg,_⟩
    · exact (by decide : (0 : ℕ) ≠ 2) ht |>.elim
    rw [he _ m hm]
    exact (h r hr).2 hg m hm

/-- The accepted classes and all their coefficient witnesses are computed
from the input alone. The finite lists on the other classes additionally
take the common bound as an argument. -/
theorem general_quotient_report :
    ∃ f : QuotientInput → Part (List MergedOutput), Partrec f ∧ Partrec rejectedList ∧
      ∀ input (p : CodedPair.{0} input) (z : 𝓞 p.K), Represents p.a input.2.1 (z : p.K) →
        z ≠ 0 → ∃ l ∈ f input, ∃ M : ℕ, 1 ≤ M ∧
          List.Forall₂ (fun r v => MergedResult p r v ∧
            (v.1 ≠ 2 → ∃ t, rejectedList (input,r,M) = Part.some t ∧
              ∀ m, m ∈ t ↔ quotientTruth (placeSupport z) p.F p.G (autoStep input.1 1 * m + r)) ∧
            (∀ m ≥ M, quotientTruth (placeSupport z) p.F p.G (autoStep input.1 1 * m + r) →
              v.1 = 2) ∧
            (v.1 = 2 → ∀ m ≥ M, seriesValue p.G (autoStep input.1 1 * m + r) ≠ 0))
            (List.range (autoStep input.1 1)) l := by
  obtain ⟨f,hf,hs⟩ := merged_outputs_partrec.{0}
  refine ⟨f,hf,rejectedList_partrec,fun u q z hz hn => ?_⟩
  obtain ⟨l,hl,hres⟩ := hs u q
  obtain ⟨M,hM,h⟩ := merged_bound (p := q) hz hn
  refine ⟨l,hl,M,hM,?_⟩
  obtain ⟨hlen,hget⟩ := List.forall₂_iff_get.mp hres
  refine List.forall₂_iff_get.mpr ⟨hlen,fun i hi hj => ?_⟩
  exact ⟨hget i hi hj, h _ (List.mem_range.mp (List.get_mem _ ⟨i,hi⟩)) _ (hget i hi hj)⟩

end Q474.Decision.FieldCode
