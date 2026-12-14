import Q474.Decision.MultiplierTransfer

namespace Q474.Decision.FieldCode

open Q474.Arithmetic Q474.Arithmetic.StackField OAI.NumberTheory.Transcendence.Effective
noncomputable section
universe u

variable {K : Type*} [Field K]

def EncodesMultiplier (a : K) (F G : List (K × Polynomial K)) (z : K × Polynomial K)
    (code : List (List Code × Code)) : Prop :=
  ∃ L, MultiplierWitness F G z.2 L ∧ SeriesRepresents a code (toSeries L)

theorem effective_merged_family :
    Can (ALL (K : Type*) [Field K] [CharZero K] (a : K),
      letI := fieldRep a
      fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate K ⟶ₑ
      INPUT (F G : List (K × Polynomial K)),
      ALL (_ : ∀ z ∈ G, ∃ L, MultiplierWitness F G z.2 L),
      FIND l : QuotientFamilyCode, List.Forall₂ (EncodesMultiplier a F G) G l) := by
  eff_intro K _ _ a
  let : ERep K := fieldRep a
  eff_intro' F G h
  eff_apply can_list_choose (K × Polynomial K) (List (List Code × Code))
    (EncodesMultiplier a F G) G
  · eff
  eff_intro z hz
  eff_obtain L hL := effective_multiplier_search K F G z.2 (h z hz)
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_have : getE (toSeries L)
  · eff_apply effective_toSeries K L <;> eff
  eff_obtain code he := effective_write_series K a (toSeries L)
  · eff
  eff_use code
  · eff
  exact ⟨L,hL,he⟩

abbrev MergedOutput := ℕ × QuotientFamilyCode

def MergedResult {input : QuotientInput} (p : CodedPair input) (r : ℕ) (v : MergedOutput) : Prop :=
  let F := clearedTerms (decodedTerms p.F) 1 r
  let G := clearedTerms (decodedTerms p.G) 1 r
  (G = [] ∧ v = (0,[])) ∨
    (G ≠ [] ∧ ((v = (1,[]) ∧ ¬ ∃ q : Polynomial p.K, q ≠ 0 ∧ HasMultiplier F G q) ∨
      (v.1 = 2 ∧ List.Forall₂ (EncodesMultiplier p.a F G) G v.2)))

set_option maxHeartbeats 1600000 in
theorem effective_merged_outputs :
    Can (INPUT input : QuotientInput, ALL p : CodedPair.{u} input,
      FIND l : List MergedOutput,
        List.Forall₂ (MergedResult p) (List.range (autoStep input.1 1)) l) := by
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
  eff_have : enumerate p.K
  · eff_apply effective_enumeration p.K p.a input.1 p.hgen p.hr <;> eff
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
  eff_apply can_list_choose ℕ MergedOutput (MergedResult p) (List.range (autoStep input.1 1))
  · eff
  eff_intro r _
  have he := p.hr.1.trans ((Field.primitive_element_iff_minpoly_natDegree_eq ℚ p.a).mp p.hgen)
  let F := clearedTerms (decodedTerms p.F) 1 r
  let G := clearedTerms (decodedTerms p.G) 1 r
  eff_have : getE F
  · eff_apply effective_cleared p.K input.1 _ 1 r he <;> eff
  eff_have : getE G
  · eff_apply effective_cleared p.K input.1 _ 1 r he <;> eff
  eff_cases h : G = []
  · eff
  · eff_use (0,[])
    · eff
    exact Or.inl ⟨h,rfl⟩
  have hn : ∀ z ∈ G, z.2 ≠ 0 := fun z hz => (reducedTerms_nonzero _ z hz).2
  have hc := cleared_multiplier_test (decodedTerms p.F) (decodedTerms p.G) 1 r h
  eff_have : getE (monicContent G)
  · eff_apply effective_monicContent p.K G <;> eff
  eff_cases ht : HasMultiplier F G (monicContent G)
  · eff_apply effective_has_multiplier p.K p.a input.1 F G (monicContent G) p.hgen p.ha p.hr
      (monicContent_monic h hn).ne_zero (cleared_pair_models _ _ 1 r) <;> eff
  · eff_obtain l hl := effective_merged_family p.K p.a F G (hc.2 ht)
    · eff
    · eff
    · eff
    · eff
    · eff
    eff_use (2,l)
    · eff
    exact Or.inr ⟨h,Or.inr ⟨rfl,hl⟩⟩
  · eff_use (1,[])
    · eff
    exact Or.inr ⟨h,Or.inl ⟨rfl,mt hc.1.mp ht⟩⟩

theorem merged_outputs_partrec :
    ∃ f : QuotientInput → Part (List MergedOutput), Partrec f ∧
      ∀ input (p : CodedPair.{u} input), ∃ l ∈ f input,
        List.Forall₂ (MergedResult p) (List.range (autoStep input.1 1)) l :=
  (can_param_iff_partrec CodedPair (fun input p l =>
    List.Forall₂ (MergedResult p) (List.range (autoStep input.1 1)) l)).mp
    effective_merged_outputs

end
end Q474.Decision.FieldCode
