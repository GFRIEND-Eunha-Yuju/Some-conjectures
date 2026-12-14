import Q474.Arithmetic.CodedDivision
import Q474.Arithmetic.DivisionClasses

/-! Compose the exact division algorithm with the original finite-place
support test. The only supplied bound is the cutoff for the three
arithmetic obstructions on the cleared classes. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith
noncomputable section
universe u

variable {K : Type*} [Field K] [NumberField K]

def ClassCuts (S : Set (FinPlace K)) (F G : List (K × Polynomial K)) (r M : ℕ) : Prop :=
  ∃ H : Subgroup Kˣ, UniqueProds H ∧
    ∃ P Q, Models H.subtype (clearedTerms F 1 r) P ∧
      Models H.subtype (clearedTerms G 1 r) Q ∧
      let χ := (Units.coeHom K).comp H.subtype
      (Q ≠ 0 → ∀ m ≥ M, recurrenceEval χ m Q ≠ 0) ∧
      (¬ Q ∣ P → ∀ m, Hits χ S P Q m → m < M) ∧
      (Q ≠ 0 → ∀ R, P = Q * R → ∀ γ ∈ R.coeff.support, ∀ v : FinPlace K, v ∉ S →
        1 < v.valuation K (χ γ) →
        ∀ m, recurrenceEval χ m R ∈ S.integer K → m < M)

def ArithmeticCuts (S : Set (FinPlace K)) (F G : List (List K × K)) (M : ℕ) : Prop :=
  1 ≤ M ∧ ∀ r < torsionStep (Module.finrank ℚ K) 1,
    ClassCuts S (decodedTerms F) (decodedTerms G) r M

theorem arithmetic_classes (S : Set (FinPlace K)) (F G : List (List K × K)) (M : ℕ)
    (hc : ArithmeticCuts S F G M) (Hs : List (List (List K × K)))
    (hh : QuotientLists (decodedTerms F) (decodedTerms G) Hs)
    (r : ℕ) (hr : r < torsionStep (Module.finrank ℚ K) 1) :
    (∀ m ≥ M, ¬ quotientTruth S F G (torsionStep (Module.finrank ℚ K) 1 * m + r)) ∨
    ∃ H ∈ Hs, (∀ t ∈ H, t.2 ∈ S.integer K) ∧ ∀ m ≥ M,
      (quotientTruth S F G (torsionStep (Module.finrank ℚ K) 1 * m + r) ↔
        seriesValue H m ∈ S.integer K) := by
  obtain ⟨H,hH,P,Q,hf,hg,hn,hd,hp⟩ := hc.2 r hr
  have aux := division_class H.subtype (fun _ _ h => Subtype.ext h) S P Q
    (decodedTerms F) (decodedTerms G) (torsionStep (Module.finrank ℚ K) 1) r M hc.1
    (fun m hm => (clearedTerms_eval _ 1 r m hm).symm.trans (hf.1 m))
    (fun m hm => (clearedTerms_eval _ 1 r m hm).symm.trans (hg.1 m)) hn hd hp Hs
  have h := aux (by
    obtain ⟨v,hv,hm⟩ := hh r hr
    rcases hv with ⟨_,hdv⟩ | ⟨L,hv,hu,hz,he⟩
    · exact Or.inl (hdv H hH P Q hf hg)
    refine Or.inr ⟨L,hm _ hv,hu,hz,fun m h => ?_⟩
    simpa only [clearedTerms, reducedTerms_eval _ _ h] using he m h)
  simpa only [quotientTruth, toSeries_eval, decodedTerms_eval] using h

theorem report_spec {input : QuotientInput} (p : CodedPair input)
    (z : 𝓞 p.K) (hz : Represents p.a input.2.1 (z : p.K)) (M : ℕ)
    (hc : ArithmeticCuts (placeSupport z) p.F p.G M)
    {l : QuotientFamilyCode} (hl : EncodedQuotients input p l) :
    ∃ t, steppedReport (input,l,M) = Part.some t ∧ 0 < t.2.1 ∧
      ∀ n, codeMem t n ↔ quotientTruth (placeSupport z) p.F p.G n := by
  obtain ⟨Hs,hcodes,hh⟩ := hl
  apply steppedReport_correct p.hgen p.ha p.hr hz p.hf p.hg hcodes
  simp only [automatic_step_eq p.hgen p.hr]
  exact arithmetic_classes _ _ _ _ hc Hs hh

theorem coded_quotient_report :
    ∃ f : QuotientInput × ℕ → Part PeriodicCode, Partrec f ∧
      ∀ input (p : CodedPair.{u} input) (z : 𝓞 p.K), Represents p.a input.2.1 (z : p.K) →
        ∀ M, ArithmeticCuts (placeSupport z) p.F p.G M →
        ∃ t, f (input,M) = Part.some t ∧ 0 < t.2.1 ∧
          ∀ n, codeMem t n ↔ quotientTruth (placeSupport z) p.F p.G n := by
  obtain ⟨g,hg,hs⟩ := quotient_lists_partrec.{u}
  have he : Computable (fun z : (QuotientInput × ℕ) × QuotientFamilyCode =>
      (z.1.1,z.2,z.1.2)) :=
    (Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.snd.comp Computable.fst))
  refine ⟨fun u => (g u.1).bind fun l => steppedReport (u.1,l,u.2),
    (hg.comp Computable.fst).bind (steppedReport_partrec.comp he).to₂, ?_⟩
  intro input p z hz M hc
  obtain ⟨l,hl,hh⟩ := hs input p
  obtain ⟨t,ht,hp,ht'⟩ := report_spec p z hz M hc hh
  refine ⟨t,?_,hp,ht'⟩
  change ((g input).bind fun l => steppedReport (input,l,M)) = Part.some t
  rw [Part.eq_some_iff.mpr hl, Part.bind_some, ht]

end
end Q474.Arithmetic.StackField
