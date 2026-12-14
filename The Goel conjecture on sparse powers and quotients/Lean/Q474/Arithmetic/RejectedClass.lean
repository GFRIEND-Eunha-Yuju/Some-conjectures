import Q474.Arithmetic.CodedContent
import Q474.Arithmetic.BaseFieldCounts
import Q474.Decision.QuotientReport

/-! Exact tables on the failed classes of a general denominator. The
input cutoff concerns only a failure of the content identity. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode NumberField IsDedekindDomain MonoidAlgebra
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

def NondivisionBound (S : Set (HeightOneSpectrum (𝓞 K))) (F G : List (K × Polynomial K))
    (M : ℕ) : Prop :=
  ¬ HasMultiplier F G (monicContent G) →
    ∀ m, evalTermList G m ≠ 0 → evalTermList F m / evalTermList G m ∈ S.integer K → m < M

theorem nondivision_of_counts (S : Set (HeightOneSpectrum (𝓞 K)))
    {F G : List (K × Polynomial K)} {H : Subgroup Kˣ}
    {P Q : MonoidAlgebra (Polynomial K) H} (hf : Models H.subtype F P) (hg : Models H.subtype G Q)
    (a u : MonoidAlgebra (Polynomial K) H) {l : ℕ}
    (p : Fin l → MonoidAlgebra (Polynomial K) H)
    (f g : Fin l → ℕ) (hu : IsUnit u)
    (hF : P = a * ∏ j, p j ^ f j)
    (hG : Q = single (1 : H) (monicContent G) * (u * ∏ j, p j ^ g j))
    (M : ℕ)
    (hcount : ∀ m ≥ M, let ev := recurrenceEval ((Units.coeHom K).comp H.subtype) m
      ev a ≠ 0 ∧ ev (single (1 : H) (monicContent G) * u) ≠ 0 ∧
        ∃ B : BranchCounts (𝓞 K) K l, (∀ i, B.z i = ev (p i)) ∧ (∀ i, B.z i ≠ 0) ∧
          ∀ v ∈ B.V, v ∉ S ∧ (Counter.placeOrder v K).ord (ev a) = 0 ∧
            (Counter.placeOrder v K).ord (ev (single (1 : H) (monicContent G) * u)) = 0) :
    NondivisionBound S F G M := by
  intro hn
  rcases quotient_from_base_counts ((Units.coeHom K).comp H.subtype) S P Q a u
    (monicContent G) p f g hu hF hG M hcount with ⟨R,hR⟩ | h
  · apply (hn ?_).elim
    refine ⟨mapDomainRingHom (Polynomial K) H.subtype R,0,fun m _ => ?_⟩
    rw [hf.1,hg.1,eval_embedding,hR]
  intro m
  rw [hf.1,hg.1]
  exact h m

abbrev RejectedInput := QuotientInput × ℕ × ℕ

def partialHits (v : RejectedInput) (m : ℕ) : Part Bool :=
  quotientHit v.1 (autoStep v.1.1 1 * m + v.2.1)

theorem partialHits_partrec : Partrec₂ partialHits := by
  have hs : Computable (fun v : RejectedInput × ℕ => autoStep v.1.1.1 1) :=
    autoStep_primrec.to_comp.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Computable.const 1)
  exact (quotientHit_partrec.comp (Computable.fst.comp Computable.fst)
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hs Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.fst)))).to₂

def rejectedList (v : RejectedInput) : Part (List ℕ) :=
  (partialTabulateCode (fun x => Part.some x.2.2) (fun _ => Part.some 0)
    partialHits v).map (fun t => t.2.2.1)

theorem rejectedList_partrec : Partrec rejectedList := by
  have ha : Computable (fun v : RejectedInput => v.2.2) := Computable.snd.comp Computable.snd
  have hb : Computable₂ (fun (_ : RejectedInput) (t : PeriodicCode) => t.2.2.1) :=
    Computable₂.mk (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  exact (partialTabulateCode_partrec ha.partrec (Computable.const 0).partrec
    partialHits_partrec).map hb

theorem rejectedList_correct {input : QuotientInput} (p : CodedPair input)
    (z : 𝓞 p.K) (hz : Represents p.a input.2.1 (z : p.K))
    (r M : ℕ) (hM : 1 ≤ M) {v : ContentCode}
    (hv : EncodedContent p r v) (ht : v.1 ≠ 2)
    (hb : NondivisionBound (placeSupport z) (clearedTerms (decodedTerms p.F) 1 r)
      (clearedTerms (decodedTerms p.G) 1 r) M) :
    ∃ l, rejectedList (input,r,M) = Part.some l ∧
      ∀ m, m ∈ l ↔ quotientTruth (placeSupport z) p.F p.G (autoStep input.1 1 * m + r) := by
  have hcut (m : ℕ)
      (h : quotientTruth (placeSupport z) p.F p.G (autoStep input.1 1 * m + r)) : m < M := by
    by_contra! hm
    have he (X : List (List p.K × p.K)) :
        seriesValue X (autoStep input.1 1 * m + r) =
          evalTermList (clearedTerms (decodedTerms X) 1 r) m := by
      rw [clearedTerms_eval _ _ _ _ (hM.trans hm), decodedTerms_eval,
        automatic_step_eq p.hgen p.hr]
    rw [quotientTruth, he, he] at h
    obtain ⟨_,_,hc⟩ := hv
    rcases hc with ⟨hg,_⟩ | ⟨_,⟨hn,_⟩ | ⟨_,_,h2⟩⟩
    · exact h.1 (by rw [hg]; rfl)
    · exact (hb hn _ h.1 h.2).not_ge hm
    · exact ht (congrArg Prod.fst h2)
  choose t htest hiff using fun m =>
    quotientHit_correct p.hgen p.ha p.hr hz p.hf p.hg (autoStep input.1 1 * m + r)
  refine ⟨(List.range M).filter t,?_,fun m => ?_⟩
  · unfold rejectedList
    rw [partialTabulateCode_eq (x := (input,r,M)) (test := partialHits)
      (cut := fun x : RejectedInput => Part.some x.2.2)
      (period := fun _ => Part.some 0) (truth := t) (c := M) (p := 0) rfl rfl
      (fun i _ => htest i) (fun i hi => (Nat.not_lt_zero i hi).elim),Part.map_some]
    rfl
  · rw [List.mem_filter,List.mem_range,hiff]
    exact and_iff_right_of_imp (hcut m)

end
end Q474.Arithmetic.StackField
