import Q474.Decision.WordTest
import Q474.Decision.RelationBound
import Q474.Decision.RelationData

namespace Q474.Decision.FieldCode

abbrev FamilyInput := List Rational.Code × List Code
abbrev RelationInput := List Rational.Code × ℕ × List Code
abbrev RelationTable := ℕ × List (List ℕ)

def relationRow (u : RelationInput) (j : List ℕ) : Option (List ℕ) :=
  bif wordTest u.1 u.2.1 u.2.2 j then some j else none

def shortList (u : RelationInput) : List (List ℕ) :=
  (box u.2.1 u.2.2.length).filterMap (relationRow u)

theorem shortList_primrec : Primrec shortList := by
  have hb : Primrec (fun u : RelationInput => box u.2.1 u.2.2.length) :=
    box_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
  have hr : Primrec₂ relationRow :=
    Primrec₂.mk (Primrec.cond (wordTest_primrec.comp Primrec.fst Primrec.snd)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none))
  exact Primrec.listFilterMap hb hr

theorem mem_shortList (u : RelationInput) (j : List ℕ) :
    j ∈ shortList u ↔ j ∈ box u.2.1 u.2.2.length ∧ wordTest u.1 u.2.1 u.2.2 j = true := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := List.mem_filterMap.mp h
    cases ht : wordTest u.1 u.2.1 u.2.2 k with
    | false => simp [relationRow, ht] at he
    | true =>
      simp only [relationRow, ht, Bool.cond_true, Option.some.injEq] at he
      exact he ▸ And.intro hk ht
  · rintro ⟨hj, ht⟩
    exact List.mem_filterMap.mpr ⟨j, hj, by simp [relationRow, ht]⟩

def relationSize (u : FamilyInput) (dy : ℕ × ℕ) : ℕ :=
  packingSize u.1.length (Rational.rootBound u.1) (dy.2 ^ u.2.length) (dy.1 ^ u.2.length)

theorem relationSize_primrec : Primrec₂ relationSize := by
  have hr : Primrec (fun z : FamilyInput × (ℕ × ℕ) => z.1.1) := Primrec.fst.comp Primrec.fst
  have hl : Primrec (fun z : FamilyInput × (ℕ × ℕ) => z.1.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)
  have hy := Rational.pow_nat_primrec.comp (Primrec.snd.comp Primrec.snd) hl
  have hd := Rational.pow_nat_primrec.comp (Primrec.fst.comp Primrec.snd) hl
  have h := packingSize_primrec.comp ((Primrec.list_length.comp hr).pair
    ((Rational.rootBound_primrec.comp hr).pair (hy.pair hd)))
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

noncomputable def relationList (u : FamilyInput) : Part RelationTable :=
  (familyData u).map fun dy =>
    (relationSize u dy, shortList (u.1, relationSize u dy, u.2))

theorem relationList_partrec : Partrec relationList := by
  have hb : Primrec (fun z : FamilyInput × (ℕ × ℕ) => relationSize z.1 z.2) :=
    relationSize_primrec.comp Primrec.fst Primrec.snd
  have hm := hb.pair (shortList_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
    (hb.pair (Primrec.snd.comp Primrec.fst))))
  exact familyData_partrec.map (Computable₂.mk hm.to_comp)

variable {K : Type*} [Field K] [NumberField K] {a : K}
  {rel : List Rational.Code} {ps : List Code} {n : ℕ}

def decodedRow (B : ℕ) (j : Fin n → ℕ) : Fin n → ℤ := fun i => (j i : ℤ) - B

theorem shortList_iff (hr : Rational.Relation a rel)
    (x : Fin n → Kˣ) (hx : List.Forall₂ (Represents a) ps (List.ofFn fun i => (x i : K)))
    (B : ℕ) (j : Fin n → ℕ) :
    List.ofFn j ∈ shortList (rel, B, ps) ↔
      (∀ i, j i ≤ 2 * B) ∧ groupWord x (decodedRow B j) = 1 := by
  have hl : ps.length = n := by simpa using hx.length_eq
  rw [mem_shortList, mem_box]
  change (_ ∧ ∀ k ∈ List.ofFn j, k ≤ 2 * B) ∧ wordTest rel B ps (List.ofFn j) = true ↔ _
  rw [wordTest_iff hr x j B hx]
  constructor
  · rintro ⟨⟨_, h⟩, he⟩
    exact ⟨fun i => h _ ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩), he⟩
  · rintro ⟨h, he⟩
    refine ⟨⟨List.length_ofFn.trans hl.symm, ?_⟩, he⟩
    intro k hk
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hk
    exact h i

/-- All rows are relations and the rows generate every relation by addition. -/
def GeneratesRelations (x : Fin n → Kˣ) (t : RelationTable) : Prop :=
  (∀ j ∈ t.2, j.length = n) ∧
  (∀ j : Fin n → ℕ, List.ofFn j ∈ t.2 → groupWord x (decodedRow t.1 j) = 1) ∧
  ∀ P : (Fin n → ℤ) → Prop, (∀ u v, P u → P v → P (u + v)) →
    (∀ j : Fin n → ℕ, List.ofFn j ∈ t.2 → P (decodedRow t.1 j)) →
    ∀ w, groupWord x w = 1 → P w

theorem relationList_correct (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (x : Fin n → Kˣ) (hx : List.Forall₂ (Represents a) ps (List.ofFn fun i => (x i : K))) :
    ∃ t, relationList (rel, ps) = Part.some t ∧ GeneratesRelations x t := by
  obtain ⟨dy, he, hd, hy, hi, hb⟩ := familyData_correct hgen ha hr hx
  let B := relationSize (rel, ps) dy
  have hl : ps.length = n := by simpa using hx.length_eq
  have hmem (i : Fin n) : (x i : K) ∈ List.ofFn (fun i => (x i : K)) :=
    (List.mem_ofFn' _ _).mpr ⟨i, rfl⟩
  refine ⟨(B, shortList (rel, B, ps)), by simp only [relationList, he, Part.map_some, B],
    fun j hj => ((mem_box _).mp ((mem_shortList _ _).mp hj).1).1.trans hl,
    fun j hj => ((shortList_iff hr x hx B j).mp hj).2, ?_⟩
  intro P hadd hrows w hw
  refine relation_induction a hgen (Rational.rootBound rel) dy.2 dy.1 (Nat.succ_pos _)
    hy hd ha (Rational.root_norm hr) x (fun i => hi _ (hmem i))
    (fun i => hb _ (hmem i)) P hadd ?_ w hw
  intro u hu hsmall
  have hbound (i : Fin n) : (u i).natAbs ≤ B := by
    simpa only [B, relationSize, hr.1, hl, Fintype.card_fin] using hsmall i
  let j := fun i => digit B (u i)
  have hdec : decodedRow B j = u := by
    funext i
    have := hbound i
    change (digit B (u i) : ℤ) - B = u i
    unfold digit
    omega
  have hj := (shortList_iff hr x hx B j).mpr ⟨fun i => digit_le (hbound i), by rw [hdec, hu]⟩
  rw [← hdec]
  exact hrows j hj

end Q474.Decision.FieldCode
