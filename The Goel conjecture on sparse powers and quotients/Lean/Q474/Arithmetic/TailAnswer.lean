import Q474.Arithmetic.SimpleReport
import Q474.Arithmetic.EffectiveResidues

/-! The two outcomes of the quotient test give the complete eventual
truth pattern, without the bound on the exceptional prefix. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith
noncomputable section

variable {input : QuotientInput} (p : CodedPair.{0} input) (S : Set (FinPlace p.K))

def ClassTruth (r m : ℕ) : Prop :=
  quotientTruth S p.F p.G (autoStep input.1 1 * m + r)

theorem class_truth_iff (r m : ℕ) (hm : 1 ≤ m) :
    ClassTruth p S r m ↔
      evalTermList (clearedTerms (decodedTerms p.G) 1 r) m ≠ 0 ∧
      evalTermList (clearedTerms (decodedTerms p.F) 1 r) m /
        evalTermList (clearedTerms (decodedTerms p.G) 1 r) m ∈ S.integer p.K := by
  simp only [ClassTruth, quotientTruth, automatic_step_eq p.hgen p.hr,
    clearedTerms_eval _ _ _ _ hm, decodedTerms_eval]

def ReadyClass (r : ℕ) (v : Option (List (List p.K × p.K))) : Prop :=
  clearedTerms (decodedTerms p.G) 1 r ≠ [] ∧ v ≠ none ∧
    ∀ t ∈ v.toList.flatten, t.2 ∈ S.integer p.K

theorem ready_residues (r : ℕ) (v : Option (List (List p.K × p.K)))
    (hv : DivisionAnswer (clearedTerms (decodedTerms p.F) 1 r)
      (clearedTerms (decodedTerms p.G) 1 r) v) (h : ReadyClass p S r v) {t : Residues}
    (ht : ResidueSpec (fun m => seriesValue v.toList.flatten m ∈ S.integer p.K) t) :
    ResidueSpec (ClassTruth p S r) t := by
  obtain ⟨D,hD,hden⟩ := pair_denominator_bound p r h.1
  rcases hv with ⟨he,_⟩ | ⟨L,rfl,_,_,hL⟩
  · exact (h.2.1 he).elim
  obtain ⟨hp,hb,N,hN⟩ := ht
  refine ⟨hp,hb,max D N,fun m hm => ?_⟩
  obtain ⟨hd,hn⟩ := max_le_iff.mp hm
  have hm' := hD.trans hd
  rw [class_truth_iff p S r m hm', and_iff_right (hden m hd), hL m hm',
    mul_comm, mul_div_cancel_right₀ _ (hden m hd)]
  simpa only [Option.toList_some,List.flatten_cons,List.flatten_nil,List.append_nil,
    toSeries_eval] using hN m hn

set_option maxHeartbeats 1400000 in
theorem unready_residues (hS : S.Finite) (hs : termDegree (decodedTerms p.G) = 0)
    (r : ℕ) (hr : r < autoStep input.1 1) (v : Option (List (List p.K × p.K)))
    (hv : DivisionAnswer (clearedTerms (decodedTerms p.F) 1 r)
      (clearedTerms (decodedTerms p.G) 1 r) v) (h : ¬ ReadyClass p S r v) :
    ResidueSpec (ClassTruth p S r) (1,[]) := by
  rw [automatic_step_eq p.hgen p.hr] at hr
  obtain ⟨M,hM⟩ := simple_arithmetic_cuts p S hS hs
  have hc := hM M le_rfl
  refine ⟨Nat.zero_lt_one,fun j hj => (List.not_mem_nil hj).elim,M,fun m hm =>
    iff_of_false ?_ (List.not_mem_nil)⟩
  intro hh
  have hG : clearedTerms (decodedTerms p.G) 1 r ≠ [] := by
    intro hz
    exact ((class_truth_iff p S r m (hc.1.trans hm)).mp hh).1 (by rw [hz]; rfl)
  obtain ⟨H,hH,P,Q,hf,hg,hn,hd,hp⟩ := hc.2 r hr
  have aux := division_class H.subtype (fun _ _ h => Subtype.ext h) S P Q
    (decodedTerms p.F) (decodedTerms p.G) (torsionStep (Module.finrank ℚ p.K) 1) r M hc.1
    (fun m hm => (clearedTerms_eval _ 1 r m hm).symm.trans (hf.1 m))
    (fun m hm => (clearedTerms_eval _ 1 r m hm).symm.trans (hg.1 m)) hn hd hp v.toList
  have he := aux (by
    rcases hv with ⟨_,hdv⟩ | ⟨L,rfl,hu,hz,he⟩
    · exact Or.inl (hdv H hH P Q hf hg)
    refine Or.inr ⟨L,by simp,hu,hz,fun m h => ?_⟩
    simpa only [clearedTerms,reducedTerms_eval _ _ h] using he m h)
  rcases he with hn | ⟨L,hL,hb,_⟩
  · apply hn m hm
    simpa only [ClassTruth,quotientTruth,automatic_step_eq p.hgen p.hr,
      toSeries_eval,decodedTerms_eval] using hh
  · apply h
    cases v with
    | none => simp at hL
    | some T =>
      have e : L = T := by simpa using hL
      subst T
      exact ⟨hG,by simp,by simpa using hb⟩

end
end Q474.Arithmetic.StackField
