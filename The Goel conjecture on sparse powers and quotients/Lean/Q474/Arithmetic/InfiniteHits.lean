import Q474.Arithmetic.GlobalResidue

/-! The eventual table decides infinitude even without a bound on the
finite exceptional set. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective

theorem residue_infinite_iff {P : ℕ → Prop} {v : Residues} (hv : ResidueSpec P v) :
    Set.Infinite {n | P n} ↔ v.2 ≠ [] := by
  obtain ⟨hp,hb,N,hN⟩ := hv
  constructor
  · intro hi he
    apply hi
    apply (Finset.range N).finite_toSet.subset
    intro n hn
    apply Finset.mem_range.mpr
    exact lt_of_not_ge fun h => by
      have hm := (hN n h).mp hn
      rw [he] at hm
      exact List.not_mem_nil hm
  · intro h hf
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨B,hB⟩ := hf.bddAbove
    have hu : max N (B+1) ≤ j + v.1 * max N (B+1) := by
      apply le_trans _ (Nat.le_add_left _ _)
      simpa using Nat.mul_le_mul_right (max N (B+1)) hp
    have he : P (j + v.1 * max N (B+1)) := by
      apply (hN _ ((le_max_left _ _).trans hu)).mpr
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hb j hj)]
      exact hj
    exact (Nat.not_succ_le_self B) (((le_max_right _ _).trans hu).trans (hB he))

theorem effective_infinite_hits :
    Can (INPUT input : QuotientInput, ALL q : SimpleInput input,
      FIND b : Bool, b = true ↔
        Set.Infinite {n | quotientTruth (placeSupport q.z) q.p.F q.p.G n}) := by
  eff_intro input q
  eff_obtain v hv := effective_global_residue input q
  · eff
  eff_use decide (v.2 ≠ [])
  · eff
  · rw [decide_eq_true_eq, residue_infinite_iff hv]

theorem coded_infinite_hits :
    ∃ f : QuotientInput → Part Bool, Partrec f ∧
      ∀ input (q : SimpleInput input), ∃ b ∈ f input, b = true ↔
        Set.Infinite {n | quotientTruth (placeSupport q.z) q.p.F q.p.G n} :=
  (can_param_iff_partrec SimpleInput (fun _ q b => b = true ↔
    Set.Infinite {n | quotientTruth (placeSupport q.z) q.p.F q.p.G n})).mp effective_infinite_hits

end Q474.Arithmetic.StackField
