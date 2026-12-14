import Q474.Arithmetic.ContentAnswer
import Q474.Arithmetic.CodedDivision
import Q474.Arithmetic.MergedDegree

/-! Uniform table for polynomial denominators on the input residue
classes, with no height bound in the division test. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section
universe u

abbrev ContentCode := ℕ × List (List Code × Code)

def EncodedContent {input : QuotientInput} (p : CodedPair input) (r : ℕ)
    (v : ContentCode) : Prop :=
  ∃ xs, SeriesRepresents p.a v.2 xs ∧
    ContentAnswer (clearedTerms (decodedTerms p.F) 1 r) (clearedTerms (decodedTerms p.G) 1 r)
      (v.1,xs)

theorem effective_content_table :
    Can (INPUT input : QuotientInput, ALL p : CodedPair.{u} input,
      FIND l : List ContentCode, List.Forall₂ (EncodedContent p) (List.range (autoStep input.1 1)) l) := by
  eff_intro input p
  let : ERep p.K := fieldRep p.a
  eff_have : fieldOps p.K
  · eff_apply effective_ops p.K p.a
  eff_have : decEqE p.K
  · eff_apply effective_decEq p.K p.a input.1 p.hr
    eff
  eff_have : getE p.a
  · eff_apply effective_read p.K p.a [0] _ (gen p.a)
    eff
  eff_have : getE p.F
  · eff_apply effective_read_series p.K p.a input.2.2.1 _ p.hf
    eff
  eff_have : getE p.G
  · eff_apply effective_read_series p.K p.a input.2.2.2 _ p.hg
    eff
  eff_have : getE (decodedTerms p.F)
  · eff_apply effective_decodedTerms p.K p.F <;> eff
  eff_have : getE (decodedTerms p.G)
  · eff_apply effective_decodedTerms p.K p.G <;> eff
  eff_have : getE (autoStep input.1 1)
  · unfold autoStep
    eff_apply effective_torsionStep _ _ <;> eff
  eff_apply can_list_choose ℕ ContentCode (EncodedContent p) (List.range (autoStep input.1 1))
  · eff
  eff_intro r _
  have he := p.hr.1.trans ((Field.primitive_element_iff_minpoly_natDegree_eq ℚ p.a).mp p.hgen)
  eff_have : getE (clearedTerms (decodedTerms p.F) 1 r)
  · eff_apply effective_cleared p.K input.1 _ 1 r he <;> eff
  eff_have : getE (clearedTerms (decodedTerms p.G) 1 r)
  · eff_apply effective_cleared p.K input.1 _ 1 r he <;> eff
  have hn : ∀ z ∈ clearedTerms (decodedTerms p.G) 1 r, z.2 ≠ 0 :=
    fun z hz => (reducedTerms_nonzero _ z hz).2
  eff_obtain v hv := effective_content_answer p.K p.a input.1
    (clearedTerms (decodedTerms p.F) 1 r) (clearedTerms (decodedTerms p.G) 1 r)
    p.hgen p.ha p.hr hn (cleared_pair_models _ _ 1 r)
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_obtain cs hcs := effective_write_series p.K p.a v.2
  · eff
  eff_use (v.1,cs)
  · eff
  exact ⟨v.2,hcs,hv⟩

theorem coded_content_table :
    ∃ f : QuotientInput → Part (List ContentCode), Partrec f ∧
      ∀ input (p : CodedPair.{u} input), ∃ l ∈ f input,
        List.Forall₂ (EncodedContent p) (List.range (autoStep input.1 1)) l :=
  (can_param_iff_partrec CodedPair (fun input p l =>
    List.Forall₂ (EncodedContent p) (List.range (autoStep input.1 1)) l)).mp effective_content_table

variable {K : Type*} [Field K] [NumberField K]

theorem witnessed_progression {F G : List (List K × K)}
    (hf : ∀ z ∈ F, z.2 ≠ 0) (hg : ∀ z ∈ G, z.2 ≠ 0)
    {r : ℕ} {c : Polynomial K} {L : List (K × Polynomial K)}
    (h : MultiplierWitness (clearedTerms (decodedTerms F) 1 r)
      (clearedTerms (decodedTerms G) 1 r) c L) :
    (∀ z ∈ L, z.1 ≠ 0 ∧ z.2.natDegree ≤ termDegree (decodedTerms F)) ∧
    ∀ m : ℕ, c.eval (m : K) * seriesValue F (torsionStep (Module.finrank ℚ K) 1 * m + r) =
      seriesValue G (torsionStep (Module.finrank ℚ K) 1 * m + r) * seriesValue (toSeries L) m := by
  have aux (X : List (List K × K)) (hx : ∀ z ∈ X, z.2 ≠ 0) :
      ∀ z ∈ decodedTerms X, z.1 ≠ 0 := by
    intro z hz
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hz
    exact hx _ hx'
  refine ⟨fun z hz => ⟨(h.1 z hz).1, (h.1 z hz).2.trans (cleared_degree _ _ _)⟩,fun m => ?_⟩
  have he := h.2 m
  rw [cleared_all _ (aux F hf), cleared_all _ (aux G hg),
    decodedTerms_eval, decodedTerms_eval] at he
  rw [toSeries_eval, he]

end
end Q474.Arithmetic.StackField
