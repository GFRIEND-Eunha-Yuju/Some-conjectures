import Q474.Arithmetic.PisotCuts

namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section

variable {u : PisotInput} (p : PowerInstance u)

def PowerInstance.withCuts (bs : List ℕ)
    (h : List.Forall₂ (ClassCut p) (List.range (autoStep u.1 u.2.1)) bs) :
    PowerData (u.1,u.2.1,[],bs,u.2.2) where
  K := p.K
  a := p.a
  F := p.F
  hgen := p.hgen
  ha := p.ha
  hr := p.hr
  hf := p.hf
  hd := p.hd
  classes := by
    intro r hr
    have ht : r < (List.range (autoStep u.1 u.2.1)).length := by simpa using hr
    have hb : r < bs.length := h.length_eq ▸ ht
    have hh : ClassCut p r (bs.getD r 0) := by
      simpa [List.getD_eq_getElem?_getD,hb] using (List.forall₂_iff_get.mp h).2 r ht hb
    rcases hh with h | hlt
    · exact Or.inl h
    right
    intro m hm
    have he := hlt m hm
    change m < cutoff (([] : List ℕ).getD r 0) (bs.getD r 0) + 1
    unfold cutoff
    omega

abbrev PisotAnswer := ℕ × (ℕ × List ℕ × List ℕ) × List (List (List Code × Code))

def PisotSpec (z : PisotAnswer) : Prop :=
  0 < z.1 ∧ z.1 = autoStep u.1 u.2.1 ∧
  (∀ n, (n ∈ z.2.1.2.1 ∨ ∃ r ∈ z.2.1.2.2, ∃ m : ℕ, n = r + z.1 * m) ↔
    ∃ y : p.K, y ^ u.2.1 = seriesValue p.F n) ∧
  (∀ n, z.2.1.1 < n → ((∃ y : p.K, y ^ u.2.1 = seriesValue p.F n) ↔
    ∃ r ∈ z.2.1.2.2, ∃ m : ℕ, n = r + z.1 * m)) ∧
  List.Forall₂ (fun r cs => ∃ s : List (p.K × p.K),
    SeriesRepresents p.a cs (toSeries (simpleTerms s)) ∧
    RootWitness p.F z.1 r u.2.1 s) z.2.1.2.2 z.2.2

theorem effective_pisot_answer (hcut : EffectiveTorusPrime) :
    Can (INPUT input : PisotInput, ALL q : PowerInstance input,
      FIND z : PisotAnswer, PisotSpec q z) := by
  have hsolve := effective_Pisot_cuts hcut
  eff_intro input q
  eff_obtain bs hbs := hsolve input q
  · eff
  let v : SteppedPower := (input.1,input.2.1,[],bs,input.2.2)
  let t := q.withCuts bs hbs
  eff_have : getE v
  · unfold v
    eff
  eff_obtain l hl := effective_encoded_roots v t
  · eff
  eff_have : getE (steppedPowerReport v)
  · eff_apply effective_power_report v
    eff
  eff_have : getE (autoStep input.1 input.2.1)
  · unfold autoStep
    eff_apply effective_torsionStep _ _ <;> eff
  eff_use (autoStep input.1 input.2.1,steppedPowerReport v,l)
  · eff
  exact ⟨(autoStep_spec q.hgen q.hr q.hd).1,rfl,t.report,t.threshold,hl⟩

theorem coded_pisot_answer (hcut : EffectiveTorusPrime) :
    ∃ f : PisotInput → Part PisotAnswer, Partrec f ∧
      ∀ input (q : PowerInstance input), ∃ z ∈ f input, PisotSpec q z :=
  (can_param_iff_partrec PowerInstance (fun _ q z => PisotSpec q z)).mp
    (effective_pisot_answer hcut)

end
end Q474.Arithmetic.StackField



