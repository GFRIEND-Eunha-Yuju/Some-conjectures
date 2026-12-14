import Q474.Arithmetic.CodedDivision

/-! Effective residue classes of the integral values of an exponential
polynomial all of whose bases are integral outside the original S. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem can_local_decision :
    Can (INPUT u : LocalInput, ALL _ : ∃ b, localDecision u = Part.some b,
      FIND b, localDecision u = Part.some b) := by
  apply can_iff_partrec.mpr
  refine ⟨localDecision,localDecision_partrec,?_⟩
  rintro u ⟨b,hb⟩
  exact ⟨b,Part.eq_some_iff.mp hb,hb⟩

theorem can_series_cut :
    Can (INPUT u : SeriesInput, ALL _ : ∃ N, seriesCut u = Part.some N,
      FIND N, seriesCut u = Part.some N) := by
  apply can_iff_partrec.mpr
  refine ⟨seriesCut,seriesCut_partrec,?_⟩
  rintro u ⟨N,hN⟩
  exact ⟨N,Part.eq_some_iff.mp hN,hN⟩

theorem effective_integer :
    Can (ALL (K : Type) [Field K] [NumberField K] (a : K),
      letI := fieldRep a
      INPUT (rel : List Rational.Code) (s : Code) (x : K),
      ALL (z : 𝓞 K) (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : Represents a s (z : K)),
      getE (x ∈ (placeSupport z).integer K)) := by
  eff_intro K _ _ a
  let : ERep K := fieldRep a
  eff_intro rel s x z hgen ha hr hz
  eff_obtain p hp := effective_write K a x
  · eff
  obtain ⟨b,hb,hiff⟩ := localDecision_correct (u := (rel,s,p)) hgen ha hr hz hp
  eff_obtain t ht := can_local_decision (rel,s,p) ⟨b,hb⟩
  · eff
  eff_via t = true
  · eff
  · have he : t = b := Part.some_inj.mp (ht.symm.trans hb)
    exact propext (by rw [he,hiff])

abbrev Residues := ℕ × List ℕ

def ResidueSpec (P : ℕ → Prop) (v : Residues) : Prop :=
  0 < v.1 ∧ (∀ j ∈ v.2, j < v.1) ∧
    ∃ N : ℕ, ∀ m ≥ N, P m ↔ m % v.1 ∈ v.2

theorem effective_series_residues :
    Can (ALL (K : Type) [Field K] [NumberField K] (a : K),
      letI := fieldRep a
      INPUT (rel : List Rational.Code) (s : Code) (L : List (List K × K)),
      ALL (z : 𝓞 K) (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : Represents a s (z : K))
        (_ : ∀ t ∈ L, t.2 ∈ (placeSupport z).integer K),
      FIND v : Residues, ResidueSpec (fun m => seriesValue L m ∈ (placeSupport z).integer K) v) := by
  classical
  eff_intro K _ _ a
  let : ERep K := fieldRep a
  eff_intro rel s L z hgen ha hr hz hL
  eff_have : fieldOps K
  · eff_apply effective_ops K a
  eff_have : decEqE K
  · eff_apply effective_decEq K a rel hr
    eff
  eff_obtain ps hp := effective_write_series K a L
  · eff
  obtain ⟨N,hN,he⟩ := seriesCut_correct (u := (rel,ps)) z hgen ha hr hp hL
  eff_obtain M hM := can_series_cut (rel,ps) ⟨N,hN⟩
  · eff
  have hMN : M = N := Part.some_inj.mp (hM.symm.trans hN)
  eff_have : INPUT m : ℕ, getE (seriesValue L m ∈ (placeSupport z).integer K)
  · eff_intro m
    eff_apply effective_integer K a rel s (seriesValue L m) z hgen ha hr hz
    · eff
    · eff
    · eff_have : INPUT cs : List K, getE (Q474.Decision.horner (m : K) cs)
      · eff_intro cs
        eff_apply effective_horner K _ _ <;> eff
      unfold seriesValue
      eff
  eff_use (M.factorial,(List.range M.factorial).filter
    (fun j => decide (seriesValue L (j + M.factorial * M) ∈ (placeSupport z).integer K)))
  · eff
  · subst M
    refine ⟨Nat.factorial_pos _,fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1,
      N,fun m hm => ?_⟩
    rw [List.mem_filter, List.mem_range, and_iff_right (Nat.mod_lt m (Nat.factorial_pos _)),
      decide_eq_true_eq]
    exact Iff.of_eq (sample_period (f := fun i => seriesValue L i ∈ (placeSupport z).integer K)
      (Nat.factorial_pos N) (fun i hi => propext (he i hi)) hm).symm

end
end Q474.Arithmetic.StackField
