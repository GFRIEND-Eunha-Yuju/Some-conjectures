import PatchTest

open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

noncomputable def patchIndex (c : Coeff) (q : EqProjective) : ℕ :=
  ((List.range q.1).find? (fun i => patchTest c (q.chart i))).getD 0

theorem patchIndex_computable : Computable₂ patchIndex := by
  let step := fun a : Coeff × EqProjective => fun t : ℕ × Option ℕ =>
    Option.casesOn (motive := fun _ => Option ℕ) t.2 (cond (patchTest a.1 (a.2.chart t.1)) (some t.1) none)
      (fun i => some i)
  have hs : Computable₂ step := by
    have hc : Computable (fun z : (Coeff × EqProjective) × (ℕ × Option ℕ) => z.1.1) :=
      Computable.fst.comp Computable.fst
    have hq : Computable (fun z : (Coeff × EqProjective) × (ℕ × Option ℕ) => z.1.2) :=
      Computable.snd.comp Computable.fst
    have hi : Computable (fun z : (Coeff × EqProjective) × (ℕ × Option ℕ) => z.2.1) :=
      Computable.fst.comp Computable.snd
    have ht := patchTest_computable.comp hc (EqProjective.primrec_chart.to_comp.comp hq hi)
    exact .mk (Computable.option_casesOn (Computable.snd.comp Computable.snd)
      (Computable.cond ht (Computable.option_some.comp hi) (Computable.const none))
      (.mk (Computable.option_some.comp Computable.snd)))
  have hn : Computable (fun a : Coeff × EqProjective => a.2.1) :=
    Computable.fst.comp Computable.snd
  have hf : Computable (fun a : Coeff × EqProjective =>
      (List.range a.2.1).find? (fun i => patchTest a.1 (a.2.chart i))) := by
    refine (Computable.nat_rec hn (Computable.const (none : Option ℕ)) hs).of_eq ?_
    intro a
    induction a.2.1 with
    | zero => rfl
    | succ n ih =>
      simp only [ih, List.range_succ, List.find?_append]
      cases (List.range n).find? (fun i => patchTest a.1 (a.2.chart i)) <;>
        cases h : patchTest a.1 (a.2.chart n) <;> simp [step, h]
  exact .mk (hf.option_getD (Computable.const 0))

theorem patchIndex_spec (c : Coeff) (q : EqProjective)
    (h : ∃ i < q.1, patchTest c (q.chart i) = true) :
    patchIndex c q < q.1 ∧ patchTest c (q.chart (patchIndex c q)) = true := by
  obtain ⟨i, hi, ht⟩ := h
  unfold patchIndex
  cases he : (List.range q.1).find? (fun j => patchTest c (q.chart j)) with
  | none =>
    have hf := List.find?_eq_none.mp he i (List.mem_range.mpr hi)
    simp [ht] at hf
  | some j =>
    have hj := List.find?_some he
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some he), hj⟩

#print axioms patchIndex_computable
#print axioms patchIndex_spec

end Q478.External
