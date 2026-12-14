import Q474.Decision.TimeBound

namespace Q474.Decision.FieldCode

def ratioCodes (ps : List Code) := ps.flatMap fun p => ps.map fun q => binary 5 q p

theorem ratioCodes_primrec : Primrec ratioCodes := by
  have h : Primrec₂ (fun (z : List Code × Code) (q : Code) => binary 5 q z.2) :=
    Primrec₂.mk ((binary_primrec 5).comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  exact Primrec.list_flatMap Primrec.id (Primrec₂.mk (Primrec.list_map Primrec.fst h))

noncomputable def timeLimit (z : List Rational.Code × List Code) : Part ℕ :=
  (familyData (z.1,ratioCodes z.2)).map Prod.fst

theorem timeLimit_partrec : Partrec timeLimit :=
  (familyData_partrec.comp (Primrec.fst.pair (ratioCodes_primrec.comp Primrec.snd)).to_comp).map
    (Computable₂.mk (Computable.fst.comp Computable.snd))

variable {K : Type*} [Field K] [NumberField K] {a : K}
    {rel : List Rational.Code} {ps : List Code} {xs : List K}

theorem ratioCodes_correct (h : List.Forall₂ (Represents a) ps xs) :
    List.Forall₂ (Represents a) (ratioCodes ps) (xs.flatMap fun x => xs.map (· / x)) := by
  have hr {p : Code} {x : K} (hp : Represents a p x) :
      List.Forall₂ (Represents a) (ps.map fun q => binary 5 q p) (xs.map (· / x)) := by
    induction h with
    | nil => exact .nil
    | cons h _ ih => exact .cons (h.div hp) ih
  suffices ∀ {qs : List Code} {ys : List K}, List.Forall₂ (Represents a) qs ys →
      List.Forall₂ (Represents a) (qs.flatMap fun p => ps.map fun q => binary 5 q p)
        (ys.flatMap fun x => xs.map (· / x)) from this h
  intro qs ys hy
  induction hy with
  | nil => exact .nil
  | cons h _ ih =>
    simp only [List.flatMap_cons]
    exact List.rel_append (hr h) ih

theorem timeLimit_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel) (h : List.Forall₂ (Represents a) ps xs) :
    ∃ D, timeLimit (rel,ps) = Part.some D ∧ ∀ {ι : Type} (s : Finset ι), s.Nonempty →
      ∀ c : ι → K, (∀ i ∈ s, c i ∈ xs) → (∀ i ∈ s, c i ≠ 0) →
      ∀ e : ι → ℤ, Set.InjOn e (s : Set ι) → ∀ m : ℕ, 0 < m →
      (∑ j ∈ s, c j * (m : K) ^ e j) = 0 → m ≤ D := by
  obtain ⟨dy,hdy,hd,_,hi,_⟩ := familyData_correct hgen ha hr (ratioCodes_correct h)
  refine ⟨dy.1,by simp only [timeLimit,hdy,Part.map_some],?_⟩
  intro ι s hs c hmem hc e he
  apply time_bound s hs c hc e he hd
  intro i h₁ j h₂
  exact hi _ (List.mem_flatMap.mpr ⟨_,hmem i h₁,List.mem_map.mpr ⟨_,hmem j h₂,rfl⟩⟩)

end Q474.Decision.FieldCode
