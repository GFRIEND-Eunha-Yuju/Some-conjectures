import Q474.Arithmetic.PairCuts
import Q474.Arithmetic.CodedResidue

namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem cut_sum_le {bs : List ℕ} {b : ℕ} (h : b ∈ bs) : b ≤ bs.sum := by
  induction bs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.le_add_right _ _
    · exact (ih ht).trans (Nat.le_add_left _ _)

theorem effective_cut_sum : Can (INPUT bs : List ℕ, getE bs.sum) := by
  eff_list_induction x xs ih
  · rw [List.sum_nil]
    eff
  · rw [List.sum_cons]
    eff

def UniformPairCut {input : QuotientInput} (q : MarkedPair input) (extra : Prop) (M : ℕ) : Prop :=
  1 ≤ M ∧ ∀ r < autoStep input.1 1, PairCutSpec q extra r M

theorem effective_uniform_pair_cut (hcut : EffectiveTorusPrime) (hnz : EffectiveTorusNonzero)
    (extra : Prop) (he : extra → EffectiveTorusExpansion) :
    Can (INPUT input : QuotientInput, ALL q : MarkedPair input,
      FIND M : ℕ, UniformPairCut q extra M) := by
  have hsolve := effective_pair_cuts hcut hnz extra he
  eff_intro input q
  eff_obtain bs hbs := hsolve input q
  · eff
  eff_use (bs.sum + 1)
  · eff [effective_cut_sum]
  refine ⟨Nat.succ_pos _,fun r hr => ?_⟩
  have ht : r < (List.range (autoStep input.1 1)).length := by simpa using hr
  have hb : r < bs.length := hbs.length_eq ▸ ht
  have hh : PairCutSpec q extra r bs[r] := by
    simpa using (List.forall₂_iff_get.mp hbs).2 r ht hb
  have hs : bs[r] ≤ bs.sum + 1 := (cut_sum_le (List.getElem_mem hb)).trans (Nat.le_succ _)
  exact ⟨hh.1.mono hs,fun h hd N hN => hh.2 h hd N (hs.trans hN)⟩

theorem coded_simple_answer (hcut : EffectiveTorusPrime) (hnz : EffectiveTorusNonzero)
    (hexp : EffectiveTorusExpansion) :
    ∃ f : QuotientInput → Part (ℕ × PeriodicCode), Partrec f ∧
      ∀ input (q : SimpleInput input), ∃ t ∈ f input,
        ArithmeticCuts (placeSupport q.z) q.p.F q.p.G t.1 ∧ 0 < t.2.2.1 ∧
        ∀ n, codeMem t.2 n ↔ quotientTruth (placeSupport q.z) q.p.F q.p.G n := by
  obtain ⟨g,hg,hs⟩ := (can_param_iff_partrec MarkedPair (fun _ q M => UniformPairCut q True M)).mp
    (effective_uniform_pair_cut hcut hnz True (fun _ => hexp))
  obtain ⟨f,hf,hf'⟩ := coded_quotient_report.{0}
  have hpair : Computable₂ (fun x : QuotientInput × ℕ => fun t : PeriodicCode => (x.2,t)) :=
    Computable₂.mk ((Computable.snd.comp Computable.fst).pair Computable.snd)
  refine ⟨fun u => (g u).bind fun m => (f (u,m)).map fun t => (m,t),
    hg.bind (hf.map hpair).to₂,?_⟩
  intro input q
  obtain ⟨M,hm,hM⟩ := hs input ⟨q.p,q.z,q.hz,q.hr⟩
  have hc : ArithmeticCuts (placeSupport q.z) q.p.F q.p.G M := by
    refine ⟨hM.1,fun r hr => ?_⟩
    rw [← automatic_step_eq q.p.hgen q.p.hr] at hr
    exact (hM.2 r hr).2 trivial q.hs M le_rfl
  obtain ⟨t,ht,hp,hspec⟩ := hf' input q.p q.z q.hr M hc
  refine ⟨(M,t),?_,hc,hp,hspec⟩
  change (M,t) ∈ (g input).bind (fun m => (f (input,m)).map fun x => (m,x))
  apply Part.eq_some_iff.mp
  rw [Part.eq_some_iff.mpr hm,Part.bind_some,ht,Part.map_some]

end
end Q474.Arithmetic.StackField
