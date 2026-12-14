import Q474.Arithmetic.PowerTail

/-! The output is aligned with the canonical list of residues.
None denotes a finite class. Some [] is a certificate for a zero class. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective

abbrev RootRows := List (Option (List (List Code × Code)))

def PowerTable (input : PisotInput) (p : PowerInstance input) (l : RootRows) : Prop :=
  List.Forall₂ (PowerRow p) (List.range (autoStep input.1 input.2.1)) l

set_option maxHeartbeats 2000000 in
theorem effective_power_table :
    Can (INPUT input : PisotInput, ALL p : PowerInstance input,
      FIND l : RootRows, PowerTable input p l) := by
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
  · eff_apply effective_read_series p.K p.a input.2.2 _ p.hf
    eff
  eff_have : getE (autoStep input.1 input.2.1)
  · unfold autoStep
    eff_apply effective_torsionStep _ _ <;> eff
  unfold PowerTable
  eff_apply can_list_choose ℕ (Option (List (List Code × Code))) (PowerRow p)
    (List.range (autoStep input.1 input.2.1))
  · eff
  eff_intro r hr
  eff_obtain u hu : FIND u : ℕ × List (p.K × p.K),
      RootWitness p.F (autoStep input.1 input.2.1) r input.2.1 u.2 ∨
      pisotProbe (input,autoStep input.1 input.2.1 * u.1 + r) ≠ true
  · eff_search
    · exact p.search r (List.mem_range.mp hr)
    · eff
    · eff_intro u
      eff_apply can_semi_of_decide
      eff_have : getE (RootWitness p.F (autoStep input.1 input.2.1) r input.2.1 u.2)
      · eff_apply effective_root_test p.K _ _ _ _ _ <;> eff
      eff_have : getE (pisotProbe (input,autoStep input.1 input.2.1 * u.1 + r))
      · eff_apply effective_pisotProbe _
        eff
      eff
  eff_cases h : RootWitness p.F (autoStep input.1 input.2.1) r input.2.1 u.2
  · eff_apply effective_root_test p.K _ _ _ _ _ <;> eff
  · eff_have : getE (simpleTerms u.2)
    · unfold simpleTerms
      eff
    eff_have : getE (toSeries (simpleTerms u.2))
    · eff_apply effective_toSeries p.K _ <;> eff
    eff_obtain cs hcs := effective_write_series p.K p.a (toSeries (simpleTerms u.2))
    · eff
    eff_use some cs
    · eff
    exact Or.inr ⟨cs,u.2,rfl,hcs,h⟩
  eff_use none
  · eff
  exact p.finite r (List.mem_range.mp hr) u.1 (hu.resolve_left h)

theorem coded_power_table :
    ∃ f : PisotInput → Part RootRows, Partrec f ∧
      ∀ input (p : PowerInstance input), ∃ l ∈ f input, PowerTable input p l :=
  (can_param_iff_partrec PowerInstance PowerTable).mp effective_power_table

end Q474.Arithmetic.StackField
