import Q474.Decision.Normalize
import Q474.Decision.TraceBudget

namespace Q474.Decision.FieldCode

def familyBound (rel : List Rational.Code) (qs : List (List Rational.Code)) : ℕ :=
  qs.foldr (fun q n => max (Rational.valueBound rel q) n) 1

theorem familyBound_primrec : Primrec₂ familyBound := by
  have h : Primrec₂ (fun (z : List Rational.Code × List (List Rational.Code))
      (t : List Rational.Code × ℕ) => max (Rational.valueBound z.1 t.1) t.2) :=
    Primrec₂.mk (Primrec.nat_max.comp (Rational.valueBound_primrec.comp
      (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  exact Primrec₂.mk (Primrec.list_foldr Primrec.snd (Primrec.const 1) h)

theorem familyBound_pos (rel : List Rational.Code) (qs : List (List Rational.Code)) :
    1 ≤ familyBound rel qs := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih => exact ih.trans (le_max_right _ _)

theorem familyBound_le (rel : List Rational.Code) {q : List Rational.Code}
    {qs : List (List Rational.Code)} (h : q ∈ qs) :
    Rational.valueBound rel q ≤ familyBound rel qs := by
  induction qs with
  | nil => simp at h
  | cons c cs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

noncomputable def familyData (u : List Rational.Code × List Code) : Part (ℕ × ℕ) :=
  (findCode (Rational.coverOK u.1 u.2)).map fun qs => (Rational.bundleDen qs, familyBound u.1 qs)

theorem familyData_partrec : Partrec familyData := by
  have hm : Computable₂ (fun (u : List Rational.Code × List Code) (qs : List (List Rational.Code)) =>
      (Rational.bundleDen qs, familyBound u.1 qs)) :=
    Computable₂.mk ((Rational.bundleDen_primrec.comp Primrec.snd).pair
      (familyBound_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to_comp
  exact (findCode_partrec Rational.coverOK_primrec).map hm

variable {K : Type*} [Field K] [NumberField K] {a : K}
  {rel : List Rational.Code} {ps : List Code} {xs : List K}

theorem familyData_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (hi : List.Forall₂ (Represents a) ps xs) :
    ∃ dy, familyData (rel, ps) = Part.some dy ∧ 0 < dy.1 ∧ 1 ≤ dy.2 ∧
      (∀ x ∈ xs, IsIntegral ℤ ((dy.1 : K) * x)) ∧
      ∀ x ∈ xs, ∀ σ : K →+* ℂ, ‖σ x‖ ≤ (dy.2 : ℝ) := by
  obtain ⟨qs, hq, h⟩ := findCode_spec (Rational.coverOK_exists hr hgen hi)
  refine ⟨(Rational.bundleDen qs, familyBound rel qs), by simp only [familyData, hq, Part.map_some],
    Rational.bundleDen_pos _, familyBound_pos _ _, Rational.coverOK_integral hr ha hi h, ?_⟩
  simp only [Rational.coverOK, List.all_eq_true, List.any_eq_true] at h
  clear hq
  induction hi with
  | nil => simp
  | @cons p v ps vs hp _ ih =>
    intro x hx σ
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨q, hm, he⟩ := h p (by simp)
      rw [(Rational.rowOK_iff hr hp _).mp he]
      exact (Rational.valueBound_spec hr q σ).trans (Nat.cast_le.mpr (familyBound_le rel hm))
    · exact ih (fun q hq => h q (List.mem_cons_of_mem p hq)) _ hx σ

end Q474.Decision.FieldCode
