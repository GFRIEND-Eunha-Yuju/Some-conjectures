import Q474.Decision.RelationList

namespace Q474.Decision.FieldCode

def rowsZero (B : ℕ) (rows : List (List ℕ)) : Bool :=
  rows.all fun r => r.all fun j => decide (j = B)

theorem rowsZero_primrec : Primrec₂ rowsZero := by
  have h : Primrec₂ (fun B j : ℕ => decide (j = B)) :=
    Primrec₂.mk (PrimrecPred.decide (Primrec.eq.comp Primrec.snd Primrec.fst))
  exact list_all_primrec₂ (list_all_primrec₂ h)

theorem list_ofFn_length {α : Type*} {n : ℕ} (l : List α) (h : l.length = n) :
    ∃ f : Fin n → α, l = List.ofFn f := by
  subst n
  exact ⟨l.get, (List.ofFn_get l).symm⟩

abbrev CoordinateRows := List (List Rational.Code)

def boundData (rel : List Rational.Code) (qs : CoordinateRows) : ℕ × ℕ :=
  (Rational.bundleDen qs, familyBound rel qs)

def independentTest (u : FamilyInput) (qs : CoordinateRows) : Bool :=
  let B := relationSize u (boundData u.1 qs)
  rowsZero B (shortList (u.1, B, u.2))

theorem independentTest_primrec : Primrec₂ independentTest := by
  have hr : Primrec (fun z : FamilyInput × CoordinateRows => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hd := (Rational.bundleDen_primrec.comp Primrec.snd).pair (familyBound_primrec.comp hr Primrec.snd)
  have hb := relationSize_primrec.comp Primrec.fst hd
  have h := rowsZero_primrec.comp hb (shortList_primrec.comp
    (hr.pair (hb.pair (Primrec.snd.comp Primrec.fst))))
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

variable {K : Type*} [Field K] [NumberField K] {a : K}
  {rel : List Rational.Code} {ps : List Code} {n : ℕ}

theorem familyBound_spec (hr : Rational.Relation a rel)
    {xs : List K} (hi : List.Forall₂ (Represents a) ps xs) {qs : CoordinateRows}
    (h : Rational.coverOK rel ps qs = true) :
    ∀ x ∈ xs, ∀ σ : K →+* ℂ, ‖σ x‖ ≤ (familyBound rel qs : ℝ) := by
  simp only [Rational.coverOK, List.all_eq_true, List.any_eq_true] at h
  induction hi with
  | nil => simp
  | @cons p v ps vs hp _ ih =>
    intro x hx σ
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨q, hm, he⟩ := h p (by simp)
      rw [(Rational.rowOK_iff hr hp _).mp he]
      exact (Rational.valueBound_spec hr q σ).trans (Nat.cast_le.mpr (familyBound_le rel hm))
    · exact ih (fun q hq => h q (List.mem_cons_of_mem p hq)) _ hx σ

theorem independentTest_iff (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    (x : Fin n → Kˣ) (hx : List.Forall₂ (Represents a) ps (List.ofFn fun i => (x i : K)))
    {qs : CoordinateRows} (hq : Rational.coverOK rel ps qs = true) :
    independentTest (rel, ps) qs = true ↔ ∀ u, groupWord x u = 1 → u = 0 := by
  let B := relationSize (rel, ps) (boundData rel qs)
  have hl : ps.length = n := by simpa using hx.length_eq
  have hmem (i : Fin n) : (x i : K) ∈ List.ofFn (fun i => (x i : K)) :=
    (List.mem_ofFn' _ _).mpr ⟨i, rfl⟩
  change rowsZero B (shortList (rel, B, ps)) = true ↔ _
  simp only [rowsZero, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h w hw
    have hi := Rational.coverOK_integral hr ha hx hq
    have hb := familyBound_spec hr hx hq
    refine relation_induction a hgen (Rational.rootBound rel) (familyBound rel qs)
      (Rational.bundleDen qs) (Nat.succ_pos _) (familyBound_pos _ _) (Rational.bundleDen_pos _)
      ha (Rational.root_norm hr) x (fun i => hi _ (hmem i)) (fun i => hb _ (hmem i))
      (fun u => u = 0) (by intro u v hu hv; rw [hu, hv, add_zero]) ?_ w hw
    intro u hu hsmall
    have hbound (i : Fin n) : (u i).natAbs ≤ B := by
      simpa only [B, relationSize, boundData, hr.1, hl, Fintype.card_fin] using hsmall i
    let j := fun i => digit B (u i)
    have hdec : decodedRow B j = u := by
      funext i
      have := hbound i
      change (digit B (u i) : ℤ) - B = u i
      unfold digit
      omega
    have hj := (shortList_iff hr x hx B j).mpr ⟨fun i => digit_le (hbound i), by rw [hdec, hu]⟩
    rw [← hdec]
    funext i
    change (j i : ℤ) - B = 0
    rw [h _ hj (j i) ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩), sub_self]
  · intro h r hr' k hk
    have hl' : r.length = n := ((mem_box _).mp ((mem_shortList _ _).mp hr').1).1.trans hl
    obtain ⟨j, rfl⟩ := list_ofFn_length r hl'
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hk
    have he := congrFun (h _ ((shortList_iff hr x hx B j).mp hr').2) i
    change (j i : ℤ) - B = 0 at he
    omega

end Q474.Decision.FieldCode
