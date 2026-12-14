import Q474.Arithmetic.StackField
import Q474.Decision.DualCodes
import Q474.Arithmetic.DivisionReport

/-! Read and write term lists using stack codes for their entries. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem effective_read_list :
    Can (ALL (K : Type*) [Field K] (a : K),
      letI := fieldRep a
      INPUT ps : List Code, ALL (xs : List K) (_ : List.Forall₂ (Represents a) ps xs),
        getE xs) := by
  eff_intro K _ a
  let : ERep K := fieldRep a
  eff_intro ps xs h
  obtain ⟨he,hg⟩ := List.forall₂_iff_get.mp h
  eff_apply can_list K xs
  · rw [← he]
    eff
  eff_intro i hi
  have hj : i < ps.length := he.symm ▸ hi
  eff_apply effective_read K a ps[i] _ (hg i hj hi)
  eff

theorem effective_read_series :
    Can (ALL (K : Type*) [Field K] (a : K),
      letI := fieldRep a
      INPUT ps : List (List Code × Code), ALL (xs : List (List K × K))
        (_ : SeriesRepresents a ps xs), getE xs) := by
  eff_intro K _ a
  let : ERep K := fieldRep a
  eff_intro ps xs h
  obtain ⟨he,hg⟩ := List.forall₂_iff_get.mp h
  eff_apply can_list (List K × K) xs
  · rw [← he]
    eff
  eff_intro i hi
  have hj : i < ps.length := he.symm ▸ hi
  eff_have : getE xs[i].1
  · eff_apply effective_read_list K a ps[i].1 _ (hg i hj hi).1
    eff
  eff_have : getE xs[i].2
  · eff_apply effective_read K a ps[i].2 _ (hg i hj hi).2
    eff
  eff_change getE (xs[i].1, xs[i].2)
  eff

theorem reverse_forall₂ {α β : Type*} {p : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ (fun y x => p x y) ys xs) : List.Forall₂ p xs ys := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem effective_write_list :
    Can (ALL (K : Type*) [Field K] (a : K),
      letI := fieldRep a
      INPUT xs : List K, FIND ps : List Code, List.Forall₂ (Represents a) ps xs) := by
  eff_intro K _ a
  let : ERep K := fieldRep a
  eff_intro xs
  eff_obtain ps hp := can_list_choose K Code (fun x p => Represents a p x) xs
  · eff
  · eff_intro x _
    eff_apply effective_write K a x
    eff
  eff_use ps
  · eff
  exact reverse_forall₂ hp

theorem effective_write_series :
    Can (ALL (K : Type*) [Field K] (a : K),
      letI := fieldRep a
      INPUT xs : List (List K × K),
        FIND ps : List (List Code × Code), SeriesRepresents a ps xs) := by
  eff_intro K _ a
  let : ERep K := fieldRep a
  eff_intro xs
  eff_obtain ps hp := can_list_choose (List K × K) (List Code × Code)
    (fun x p => List.Forall₂ (Represents a) p.1 x.1 ∧ Represents a p.2 x.2) xs
  · eff
  · eff_intro x _
    eff_obtain qs hq := effective_write_list K a x.1
    · eff
    eff_obtain p hp := effective_write K a x.2
    · eff
    eff_use (qs,p)
    · eff
    · exact ⟨hq,hp⟩
  eff_use ps
  · eff
  unfold SeriesRepresents
  exact reverse_forall₂ hp

theorem effective_write_family :
    Can (ALL (K : Type*) [Field K] (a : K),
      letI := fieldRep a
      INPUT xs : List (List (List K × K)),
        FIND ps : List (List (List Code × Code)), List.Forall₂ (SeriesRepresents a) ps xs) := by
  eff_intro K _ a
  let : ERep K := fieldRep a
  eff_intro xs
  eff_obtain ps hp := can_list_choose (List (List K × K)) (List (List Code × Code))
    (fun x p => SeriesRepresents a p x) xs
  · eff
  · eff_intro x _
    eff_apply effective_write_series K a x
    eff
  eff_use ps
  · eff
  exact reverse_forall₂ hp

variable {K : Type*} [Field K]

def decodedTerms (F : List (List K × K)) : List (K × Polynomial K) :=
  F.map fun t => (t.2, listPolynomial t.1)

theorem decodedTerms_eval (F : List (List K × K)) (m : ℕ) :
    evalTermList (decodedTerms F) m = seriesValue F m := by
  simp only [decodedTerms, evalTermList, List.map_map, Function.comp_def,
    listPolynomial_eval, seriesValue]

theorem effective_decodedTerms :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT F : List (List K × K), getE (decodedTerms F)) := by
  eff_intro' K F
  eff_have : INPUT cs : List K, getE (listPolynomial cs)
  · eff_list_induction c cs ih
    · rw [listPolynomial]
      eff
    · rw [listPolynomial]
      eff
  unfold decodedTerms
  eff

end
end Q474.Arithmetic.StackField
