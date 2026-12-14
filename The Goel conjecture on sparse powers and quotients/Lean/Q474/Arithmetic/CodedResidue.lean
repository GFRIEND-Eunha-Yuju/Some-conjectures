import Q474.Arithmetic.TailAnswer

/-! Compute every eventual residue pattern from the raw input. The
cutoff for the exceptional terms is absent from the input and output. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.Effective
noncomputable section

structure SimpleInput (input : QuotientInput) where
  p : CodedPair.{0} input
  z : 𝓞 p.K
  hz : z ≠ 0
  hr : Represents p.a input.2.1 (z : p.K)
  hs : termDegree (decodedTerms p.G) = 0

def TailTable (input : QuotientInput) (q : SimpleInput input) (l : List Residues) : Prop :=
  List.Forall₂ (fun r v => ResidueSpec (ClassTruth q.p (placeSupport q.z) r) v)
    (List.range (autoStep input.1 1)) l

set_option maxHeartbeats 2000000 in
theorem effective_tail_table :
    Can (INPUT input : QuotientInput, ALL q : SimpleInput input,
      FIND l : List Residues, TailTable input q l) := by
  eff_intro input q
  let : ERep q.p.K := fieldRep q.p.a
  eff_have : fieldOps q.p.K
  · eff_apply effective_ops q.p.K q.p.a
  eff_have : decEqE q.p.K
  · eff_apply effective_decEq q.p.K q.p.a input.1 q.p.hr
    eff
  eff_have : getE q.p.a
  · eff_apply effective_read q.p.K q.p.a [0] _ (gen q.p.a)
    eff
  eff_have : enumerate q.p.K
  · eff_apply effective_enumeration q.p.K q.p.a input.1 q.p.hgen q.p.hr <;> eff
  eff_have : getE q.p.F
  · eff_apply effective_read_series q.p.K q.p.a input.2.2.1 _ q.p.hf
    eff
  eff_have : getE q.p.G
  · eff_apply effective_read_series q.p.K q.p.a input.2.2.2 _ q.p.hg
    eff
  eff_have : getE (decodedTerms q.p.F)
  · eff_apply effective_decodedTerms q.p.K q.p.F <;> eff
  eff_have : getE (decodedTerms q.p.G)
  · eff_apply effective_decodedTerms q.p.K q.p.G <;> eff
  eff_have : getE (autoStep input.1 1)
  · unfold autoStep
    eff_apply effective_torsionStep _ _ <;> eff
  eff_have : INPUT x : q.p.K, getE (x ∈ (placeSupport q.z).integer q.p.K)
  · eff_intro x
    eff_apply effective_integer q.p.K q.p.a input.1 input.2.1 x q.z q.p.hgen q.p.ha q.p.hr q.hr <;> eff
  unfold TailTable
  eff_apply can_list_choose ℕ Residues
    (fun r v => ResidueSpec (ClassTruth q.p (placeSupport q.z) r) v)
    (List.range (autoStep input.1 1))
  · eff
  eff_intro r hr
  have he := q.p.hr.1.trans ((Field.primitive_element_iff_minpoly_natDegree_eq ℚ q.p.a).mp q.p.hgen)
  eff_have : getE (clearedTerms (decodedTerms q.p.F) 1 r)
  · eff_apply effective_cleared q.p.K input.1 _ 1 r he <;> eff
  eff_have : getE (clearedTerms (decodedTerms q.p.G) 1 r)
  · eff_apply effective_cleared q.p.K input.1 _ 1 r he <;> eff
  eff_obtain v hv := effective_division_answer q.p.K q.p.a input.1
    (clearedTerms (decodedTerms q.p.F) 1 r) (clearedTerms (decodedTerms q.p.G) 1 r)
    q.p.hgen q.p.ha q.p.hr
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_cases h : ReadyClass q.p (placeSupport q.z) r v
  · unfold ReadyClass
    eff
  · eff_obtain t ht := effective_series_residues q.p.K q.p.a input.1 input.2.1 v.toList.flatten
      q.z q.p.hgen q.p.ha q.p.hr q.hr h.2.2
    · eff
    · eff
    · eff
    eff_use t
    · eff
    · exact ready_residues q.p (placeSupport q.z) r v hv h ht
  eff_use (1,[])
  · eff
  exact unready_residues q.p (placeSupport q.z) (placeSupport_finite q.hz) q.hs r
    (List.mem_range.mp hr) v hv h

theorem coded_tail_table :
    ∃ f : QuotientInput → Part (List Residues), Partrec f ∧
      ∀ input (q : SimpleInput input), ∃ v ∈ f input, TailTable input q v :=
  (can_param_iff_partrec SimpleInput TailTable).mp effective_tail_table

end
end Q474.Arithmetic.StackField
