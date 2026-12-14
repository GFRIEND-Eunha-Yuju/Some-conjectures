import Q474.Decision.OriginalCoordinates
import Q474.Decision.BasisLift

namespace Q474.Decision.FieldCode

open Q474.Arithmetic

def joinPair (u : QuotientInput) : OriginalBasisInput := (u.1, 1, u.2.2.1 ++ u.2.2.2)

theorem joinPair_primrec : Primrec joinPair := by
  have ht : Primrec (fun u : QuotientInput => u.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.fst.pair ((Primrec.const 1).pair
    (Primrec.list_append.comp (Primrec.fst.comp ht) (Primrec.snd.comp ht)))

noncomputable def pairCoordinates (u : QuotientInput) : Part BasisReport :=
  originalCoordinates (joinPair u)

theorem pairCoordinates_partrec : Partrec pairCoordinates :=
  originalCoordinates_partrec.comp joinPair_primrec.to_comp

theorem split_rows {α β : Type*} {p : α → β → Prop} {rows : List α} {xs ys : List β}
    (h : List.Forall₂ p rows (xs ++ ys)) :
    List.Forall₂ p (rows.take xs.length) xs ∧ List.Forall₂ p (rows.drop xs.length) ys := by
  induction xs generalizing rows with
  | nil => exact ⟨.nil, h⟩
  | cons x xs ih =>
    rw [List.cons_append] at h
    obtain ⟨r, rs, hr, hrest, rfl⟩ := List.forall₂_cons_right_iff.mp h
    exact ⟨.cons hr (ih hrest).1, (ih hrest).2⟩

variable {K : Type*} [Field K] [NumberField K] {a : K}

theorem pairCoordinates_correct {u : QuotientInput}
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a u.1)
    {F G : List (List K × K)} (hf : SeriesRepresents a u.2.2.1 F)
    (hg : SeriesRepresents a u.2.2.2 G) (hf0 : ∀ t ∈ F, t.2 ≠ 0) (hg0 : ∀ t ∈ G, t.2 ≠ 0) :
    ∃ t, pairCoordinates u = Part.some t ∧
      ∃ k : ℕ, ∃ y : Fin k → Kˣ, t.1.2.map (Rational.eval a) = List.ofFn (fun i => (y i : K)) ∧
        Function.Injective (basisCharacter y) ∧
        (∀ z : Fin k → ℤ, z ≠ 0 → Function.Injective
          (fun m : ℕ => (∏ i, (y i : K) ^ z i) ^ m)) ∧
        ∀ r m : ℕ,
          recurrenceEval ((Units.coeHom K).comp (basisCharacter y)) m
            (codedMerge k (autoStep u.1 1) r t.1.1 (t.2.take F.length) F hf0) =
            seriesValue F (autoStep u.1 1 * m + r) ∧
          recurrenceEval ((Units.coeHom K).comp (basisCharacter y)) m
            (codedMerge k (autoStep u.1 1) r t.1.1 (t.2.drop F.length) G hg0) =
            seriesValue G (autoStep u.1 1 * m + r) := by
  have h : SeriesRepresents a (u.2.2.1 ++ u.2.2.2) (F ++ G) := List.rel_append hf hg
  have h0 : ∀ v ∈ F ++ G, v.2 ≠ 0 := by
    intro v hv
    exact (List.mem_append.mp hv).elim (hf0 v) (hg0 v)
  obtain ⟨t, he, k, y, hy, hb, hrows, hi⟩ :=
    originalCoordinates_correct hgen ha hr Nat.zero_lt_one h h0
  refine ⟨t, he, k, y, hy, basisCharacter_injective hb, hi, fun r m => ?_⟩
  rw [List.map_append] at hrows
  obtain ⟨hF,hG⟩ := split_rows hrows
  rw [List.length_map] at hF hG
  exact ⟨eval_codedMerge y _ _ _ _ _ _ hf0 hF, eval_codedMerge y _ _ _ _ _ _ hg0 hG⟩

end Q474.Decision.FieldCode
