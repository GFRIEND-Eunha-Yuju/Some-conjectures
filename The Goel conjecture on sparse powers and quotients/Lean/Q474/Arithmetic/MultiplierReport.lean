import Q474.Arithmetic.UniformPair
import Q474.Decision.GeneralReport

namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem can_rejected_list :
    Can (INPUT u : RejectedInput, ALL _ : ∃ t, rejectedList u = Part.some t,
      FIND t, rejectedList u = Part.some t) := by
  apply can_iff_partrec.mpr
  refine ⟨rejectedList,rejectedList_partrec,?_⟩
  rintro u ⟨t,h⟩
  exact ⟨t,Part.eq_some_iff.mp h,h⟩

abbrev MultiplierRow := MergedOutput × List ℕ
abbrev MultiplierReport := ℕ × ℕ × List MultiplierRow

def MultiplierRowSpec {input : QuotientInput} (q : MarkedPair input) (r : ℕ)
    (row : MultiplierRow) : Prop :=
  MergedResult q.p r row.1 ∧
  (row.1.1 = 2 → row.2 = []) ∧
  (row.1.1 ≠ 2 → ∀ m, m ∈ row.2 ↔
    quotientTruth (placeSupport q.z) q.p.F q.p.G (autoStep input.1 1 * m + r))

def MultiplierReportSpec {input : QuotientInput} (q : MarkedPair input)
    (t : MultiplierReport) : Prop :=
  0 < t.1 ∧ t.1 = autoStep input.1 1 ∧ UniformPairCut q False t.2.1 ∧
  List.Forall₂ (MultiplierRowSpec q) (List.range t.1) t.2.2

theorem MultiplierReportSpec.tail {input : QuotientInput} {q : MarkedPair input}
    {t : MultiplierReport} (ht : MultiplierReportSpec q t) (r : ℕ) (hr : r < t.1)
    (row : MultiplierRow) (hv : MultiplierRowSpec q r row) (m : ℕ) (hm : t.2.1 ≤ m) :
    (quotientTruth (placeSupport q.z) q.p.F q.p.G (t.1 * m + r) → row.1.1 = 2) ∧
    (row.1.1 = 2 → seriesValue q.p.G (t.1 * m + r) ≠ 0) := by
  rw [ht.2.1] at hr ⊢
  have h := (ht.2.2.1.2 r hr).1
  have he (X : List (List q.p.K × q.p.K)) :
      seriesValue X (autoStep input.1 1 * m + r) =
        evalTermList (clearedTerms (decodedTerms X) 1 r) m := by
    rw [clearedTerms_eval _ _ _ _ (h.1.trans hm),decodedTerms_eval,
      automatic_step_eq q.p.hgen q.p.hr]
  constructor
  · intro hx
    rw [quotientTruth,he _ ,he _] at hx
    rcases hv.1 with ⟨hg,_⟩ | ⟨hg,⟨_,hn⟩ | ⟨h2,_⟩⟩
    · exact (hx.1 (by rw [hg]; rfl)).elim
    · have hn' := mt (cleared_multiplier_test (decodedTerms q.p.F) (decodedTerms q.p.G) 1 r hg).1.mpr hn
      exact ((h.2.2 hn' m hx.1 hx.2).not_ge hm).elim
    · exact h2
  · intro h2
    rw [he _]
    rcases hv.1 with ⟨_,heq⟩ | ⟨hg,_⟩
    · rw [heq] at h2
      exact (by decide : (0 : ℕ) ≠ 2) h2 |>.elim
    exact h.2.1 hg m hm

set_option maxHeartbeats 1800000 in
theorem effective_multiplier_answer (hcut : EffectiveTorusPrime) (hnz : EffectiveTorusNonzero) :
    Can (INPUT input : QuotientInput, ALL q : MarkedPair input,
      FIND t : MultiplierReport, MultiplierReportSpec q t) := by
  have hsolve := effective_uniform_pair_cut hcut hnz False (fun h => h.elim)
  eff_intro input q
  eff_obtain M hM := hsolve input q
  · eff
  eff_obtain vs hvs := effective_merged_outputs input q.p
  · eff
  eff_have : getE (autoStep input.1 1)
  · unfold autoStep
    eff_apply effective_torsionStep _ _ <;> eff
  eff_obtain rows hrows : FIND rows : List MultiplierRow,
      List.Forall₂ (MultiplierRowSpec q) (List.range (autoStep input.1 1)) rows
  · eff_apply can_list_choose ℕ MultiplierRow (MultiplierRowSpec q) (List.range (autoStep input.1 1))
    · eff
    eff_intro r hr
    have ht : r < (List.range (autoStep input.1 1)).length := by
      simpa using List.mem_range.mp hr
    have hv : r < vs.length := hvs.length_eq ▸ ht
    let v := vs.getD r (0,[])
    have hv' : MergedResult q.p r v := by
      simpa [v,List.getD_eq_getElem?_getD,hv] using (List.forall₂_iff_get.mp hvs).2 r ht hv
    eff_have : getE v
    · unfold v
      eff
    eff_cases h : v.1 = 2
    · eff
    · eff_use (v,[])
      · eff
      exact ⟨hv',fun _ => rfl,fun h' => (h' h).elim⟩
    obtain ⟨c,hc,hc'⟩ := merged_rejection hv' h
    obtain ⟨s,hs,hiff⟩ := rejectedList_correct q.p q.z q.hr r M hM.1 hc hc'
      (hM.2 r (List.mem_range.mp hr)).1.2.2
    eff_obtain l hl := can_rejected_list (input,r,M) ⟨s,hs⟩
    · eff
    eff_use (v,l)
    · eff
    have he : s = l := Part.some_inj.mp (hs.symm.trans hl)
    subst s
    exact ⟨hv',fun h' => (h h').elim,fun _ => hiff⟩
  eff_use (autoStep input.1 1,M,rows)
  · eff
  exact ⟨(autoStep_spec q.p.hgen q.p.hr Nat.zero_lt_one).1,rfl,hM,hrows⟩

theorem coded_multiplier_answer (hcut : EffectiveTorusPrime) (hnz : EffectiveTorusNonzero) :
    ∃ f : QuotientInput → Part MultiplierReport, Partrec f ∧
      ∀ input (q : MarkedPair input), ∃ t ∈ f input, MultiplierReportSpec q t :=
  (can_param_iff_partrec MarkedPair (fun _ q t => MultiplierReportSpec q t)).mp
    (effective_multiplier_answer hcut hnz)

end
end Q474.Arithmetic.StackField
