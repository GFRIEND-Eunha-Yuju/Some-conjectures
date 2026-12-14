import Q474.Decision.AutomaticStep
import Q474.Decision.BasisSearch
import Q474.Counter.PowerGroup

namespace Q474.Decision.FieldCode

abbrev BasisInput := List Rational.Code × ℕ × List Code

def poweredPrograms (w : ℕ) (ps : List Code) : List Code :=
  ps.map fun p => power p w

theorem poweredPrograms_primrec : Primrec₂ poweredPrograms := by
  have h : Primrec₂ (fun (z : ℕ × List Code) (p : Code) => power p z.1) :=
    Primrec₂.mk (power_primrec.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
  exact Primrec₂.mk (Primrec.list_map Primrec.snd h)

def poweredFamily (u : BasisInput) : FamilyInput :=
  (u.1, poweredPrograms (autoStep u.1 u.2.1) u.2.2)

theorem poweredFamily_primrec : Primrec poweredFamily := by
  have hr : Primrec (fun u : BasisInput => u.1) := Primrec.fst
  have hw := autoStep_primrec.comp hr (Primrec.fst.comp Primrec.snd)
  exact hr.pair (poweredPrograms_primrec.comp hw (Primrec.snd.comp Primrec.snd))

noncomputable def automaticBasis (u : BasisInput) : Part BasisData := basisSearch (poweredFamily u)

theorem automaticBasis_partrec : Partrec automaticBasis :=
  basisSearch_partrec.comp poweredFamily_primrec.to_comp

variable {K : Type*} [Field K] [NumberField K] {a : K}
  {rel : List Rational.Code} {ps : List Code} {d n : ℕ}

theorem poweredPrograms_spec (w : ℕ) {xs : List K} (hx : List.Forall₂ (Represents a) ps xs) :
    List.Forall₂ (Represents a) (poweredPrograms w ps) (xs.map (fun x => x ^ w)) := by
  induction hx with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.pow w) ih

theorem automaticBasis_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel) (hd : 0 < d)
    (x : Fin n → Kˣ) (hx : List.Forall₂ (Represents a) ps (List.ofFn fun i => (x i : K))) :
    ∃ t, automaticBasis (rel, d, ps) = Part.some t ∧
      ∃ k : ℕ, ∃ y : Fin k → Kˣ, t.2.map (Rational.eval a) = List.ofFn (fun i => (y i : K)) ∧
        WordBasis (fun i => x i ^ autoStep rel d) y t.1 := by
  let w := autoStep rel d
  obtain ⟨hw, _, hkill, _⟩ := autoStep_spec hgen hr hd
  have ht : IsMulTorsionFree (Counter.powerGroup x w) :=
    .of_not_isOfFinOrder fun z hz hfin =>
      hz (Counter.powerGroup_torsionFree x w hw hkill z hfin)
  have hp : List.Forall₂ (Represents a) (poweredPrograms w ps)
      (List.ofFn fun i => ((x i ^ w : Kˣ) : K)) := by
    simpa only [List.map_ofFn, Function.comp_def, Units.val_pow_eq_pow_val]
      using poweredPrograms_spec w hx
  exact basisSearch_correct hgen ha hr (fun i => x i ^ w) hp ht

def seriesBases (L : List (List Code × Code)) : List Code := L.map Prod.snd

theorem seriesBases_primrec : Primrec seriesBases := by
  have h : Primrec₂ (fun (_ : List (List Code × Code)) (p : List Code × Code) => p.2) :=
    Primrec₂.mk (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_map Primrec.id h

theorem seriesBases_spec {L : List (List Code × Code)} {terms : List (List K × K)}
    (h : SeriesRepresents a L terms) :
    List.Forall₂ (Represents a) (seriesBases L) (terms.map Prod.snd) := by
  unfold SeriesRepresents at h
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.2 ih

abbrev OriginalBasisInput := List Rational.Code × ℕ × List (List Code × Code)

noncomputable def originalBasis (u : OriginalBasisInput) : Part BasisData :=
  automaticBasis (u.1, u.2.1, seriesBases u.2.2)

theorem originalBasis_partrec : Partrec originalBasis := by
  have hu : Primrec (fun u : OriginalBasisInput => (u.1, u.2.1, seriesBases u.2.2)) :=
    Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (seriesBases_primrec.comp (Primrec.snd.comp Primrec.snd)))
  exact automaticBasis_partrec.comp hu.to_comp

theorem originalBasis_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel) (hd : 0 < d)
    {L : List (List Code × Code)} {terms : List (List K × K)} (h : SeriesRepresents a L terms)
    (hne : ∀ t ∈ terms, t.2 ≠ 0) :
    ∃ t, originalBasis (rel, d, L) = Part.some t ∧
      ∃ k : ℕ, ∃ y : Fin k → Kˣ, t.2.map (Rational.eval a) = List.ofFn (fun i => (y i : K)) ∧
        WordBasis (fun i : Fin terms.length =>
          Units.mk0 (terms.get i).2 (hne _ (terms.get_mem i)) ^ autoStep rel d) y t.1 := by
  let x := fun i : Fin terms.length => Units.mk0 (terms.get i).2 (hne _ (terms.get_mem i))
  have he : terms.map Prod.snd = List.ofFn (fun i => (x i : K)) := by
    change _ = List.ofFn (Prod.snd ∘ terms.get)
    rw [← List.map_ofFn, List.ofFn_get]
  have hx := seriesBases_spec h
  rw [he] at hx
  exact automaticBasis_correct hgen ha hr hd x hx

end Q474.Decision.FieldCode
