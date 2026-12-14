import Q476.AlgoBranches

/-! Finite implication tests for a relation between normalized points and
auxiliary tuples. The two endpoints belong to the same legal path, including
the single normalized tuple used for a path of length zero. -/

namespace Q476.CurveRelation

open Q476.Algo

variable {L : Type*} [Field L] {d e : ℕ} {σ : Type}

private def related (m : ℕ) (t : Fin (m + 1)) (coord : Fin e → σ)
    (R : DNF (Fin d ⊕ Fin e) L) : DNF ((Fin (m + 1) × Fin d) ⊕ σ) L :=
  DNF.rename (Sum.elim (fun i => Sum.inl (t, i)) (fun i => Sum.inr (coord i))) R

private theorem holds_related (m : ℕ) (t : Fin (m + 1)) (coord : Fin e → σ)
    (R : DNF (Fin d ⊕ Fin e) L) (z : (Fin (m + 1) × Fin d) ⊕ σ → L) :
    DNF.Holds (related m t coord R) z ↔
      DNF.Holds R (Sum.elim (fun i => z (.inl (t, i))) (fun i => z (.inr (coord i)))) := by
  rw [related, DNF.holds_rename]
  have eq : (fun i => z (Sum.elim (fun j => Sum.inl (t, j))
      (fun j => Sum.inr (coord j)) i)) =
      Sum.elim (fun i => z (.inl (t, i))) (fun i => z (.inr (coord i))) := by
    funext i
    cases i <;> rfl
  rw [eq]

variable [DecidableEq L]

private theorem pathImplication (charts : List (Fin d → PolyExpr (Fin d) L))
    (m : ℕ) (C : DNF (Fin d) L)
    (P Q : (Fin d → L) → (Fin d → L) → (σ → L) → Prop) :
    (∀ z : (Fin (m + 1) × Fin d) ⊕ σ → L,
      P (fun i => z (.inl (0, i))) (fun i => z (.inl (Fin.last m, i))) (fun i => z (.inr i)) ∧
      DNF.Holds (startsIn charts m C) (fun i => z (.inl i)) →
      Q (fun i => z (.inl (0, i))) (fun i => z (.inl (Fin.last m, i))) (fun i => z (.inr i))) ↔
    ∀ (x p : NormalPoint L d) (w : σ → L), DNF.Holds C x.val →
      partialIterate (projectiveStep charts) m x = some p → P x.val p.val w → Q x.val p.val w := by
  constructor
  · intro h x p w hx run hP
    obtain ⟨z, hz, firstEq, lastEq⟩ := (pathFormula_iff charts m x p).mpr run
    have start : DNF.Holds (startsIn charts m C) z := by
      rw [startsIn, DNF.holds_inter, DNF.holds_rename, firstEq]
      exact ⟨hz, hx⟩
    rw [← firstEq, ← lastEq] at hP ⊢
    exact h (Sum.elim z w) ⟨hP, start⟩
  · rintro h z ⟨hP, hz⟩
    rw [startsIn, DNF.holds_inter, DNF.holds_rename] at hz
    obtain ⟨x, p, firstEq, lastEq, run⟩ :=
      pathFormula_points charts m (fun i => z (.inl i)) hz.1
    have hx : DNF.Holds C x.val := by
      rw [← firstEq]
      exact hz.2
    have result := h x p (fun i => z (.inr i)) hx run
    rw [← firstEq, ← lastEq] at result
    exact result hP

variable [CharZero L] [Encodable L] [IsAlgClosed L]

/-- Every allowed auxiliary transition preserves the relation along a legal block. -/
def forward (charts : List (Fin d → PolyExpr (Fin d) L)) (j : ℕ)
    (C : DNF (Fin d) L) (R : DNF (Fin d ⊕ Fin e) L) (F : DNF (Fin e ⊕ Fin e) L) : Bool :=
  DNF.subset (@polynomialDecision L _ _ _ _ _)
    (DNF.inter
      (DNF.inter (related (σ := Fin e ⊕ Fin e) j 0 Sum.inl R) (DNF.rename Sum.inr F))
      (DNF.rename Sum.inl (startsIn charts j C)))
    (related j (Fin.last j) Sum.inr R)

theorem forward_iff (charts : List (Fin d → PolyExpr (Fin d) L)) (j : ℕ)
    (C : DNF (Fin d) L) (R : DNF (Fin d ⊕ Fin e) L) (F : DNF (Fin e ⊕ Fin e) L) :
    forward charts j C R F = true ↔
      ∀ (x p : NormalPoint L d) (y y' : Fin e → L), DNF.Holds C x.val →
        partialIterate (projectiveStep charts) j x = some p →
        DNF.Holds R (Sum.elim x.val y) → DNF.Holds F (Sum.elim y y') →
        DNF.Holds R (Sum.elim p.val y') := by
  rw [forward, DNF.subset_iff (@polynomialDecision L _ _ _ _ _)
    (@polynomialDecision_iff L _ _ _ _ _)]
  simp only [DNF.holds_inter, holds_related]
  simp only [DNF.holds_rename]
  refine Iff.trans (pathImplication (σ := Fin e ⊕ Fin e) charts j C
    (fun x _ w => DNF.Holds R (Sum.elim x (fun i => w (.inl i))) ∧ DNF.Holds F w)
    (fun _ p w => DNF.Holds R (Sum.elim p (fun i => w (.inr i))))) ?_
  constructor
  · intro h x p y y' hx run hR hF
    exact h x p (Sum.elim y y') hx run ⟨hR, hF⟩
  · intro h x p w hx run hpre
    refine h x p (fun i => w (.inl i)) (fun i => w (.inr i)) hx run hpre.1 ?_
    have eq : Sum.elim (fun i => w (.inl i)) (fun i => w (.inr i)) = w := by
      funext i
      cases i <;> rfl
    rw [eq]
    exact hpre.2

/-- A hit at the end of the block forces the initial auxiliary tuple into A. -/
def targets (charts : List (Fin d → PolyExpr (Fin d) L)) (r : ℕ)
    (C : DNF (Fin d) L) (R : DNF (Fin d ⊕ Fin e) L)
    (H : DNF (Fin d) L) (A : DNF (Fin e) L) : Bool :=
  DNF.subset (@polynomialDecision L _ _ _ _ _)
    (DNF.inter
      (DNF.inter (related r 0 id R) (DNF.rename (fun i => Sum.inl (Fin.last r, i)) H))
      (DNF.rename Sum.inl (startsIn charts r C)))
    (DNF.rename Sum.inr A)

theorem targets_iff (charts : List (Fin d → PolyExpr (Fin d) L)) (r : ℕ)
    (C : DNF (Fin d) L) (R : DNF (Fin d ⊕ Fin e) L)
    (H : DNF (Fin d) L) (A : DNF (Fin e) L) :
    targets charts r C R H A = true ↔
      ∀ (x p : NormalPoint L d) (y : Fin e → L), DNF.Holds C x.val →
        partialIterate (projectiveStep charts) r x = some p →
        DNF.Holds R (Sum.elim x.val y) → DNF.Holds H p.val → DNF.Holds A y := by
  rw [targets, DNF.subset_iff (@polynomialDecision L _ _ _ _ _)
    (@polynomialDecision_iff L _ _ _ _ _)]
  simp only [DNF.holds_inter, holds_related]
  simp only [DNF.holds_rename]
  refine Iff.trans (pathImplication (σ := Fin e) charts r C
    (fun x p y => DNF.Holds R (Sum.elim x y) ∧ DNF.Holds H p)
    (fun _ _ y => DNF.Holds A y)) ?_
  constructor
  · intro h x p y hx run hR hH
    exact h x p y hx run ⟨hR, hH⟩
  · intro h x p y hx run hpre
    exact h x p y hx run hpre.1 hpre.2

/-- Every legal block starting in C ends in H. -/
def whole (charts : List (Fin d → PolyExpr (Fin d) L)) (r : ℕ)
    (C H : DNF (Fin d) L) : Bool :=
  DNF.subset (@polynomialDecision L _ _ _ _ _) (startsIn charts r C)
    (DNF.rename (fun i => (Fin.last r, i)) H)

theorem whole_iff (charts : List (Fin d → PolyExpr (Fin d) L)) (r : ℕ)
    (C H : DNF (Fin d) L) :
    whole charts r C H = true ↔
      ∀ x p : NormalPoint L d, DNF.Holds C x.val →
        partialIterate (projectiveStep charts) r x = some p → DNF.Holds H p.val := by
  simp only [whole, DNF.subset_iff (@polynomialDecision L _ _ _ _ _)
    (@polynomialDecision_iff L _ _ _ _ _), DNF.holds_rename]
  constructor
  · intro h x p hx run
    obtain ⟨z, hz, lastEq⟩ := startsIn_pack charts r C x p hx run
    rw [← lastEq]
    exact h z hz
  · intro h z hz
    obtain ⟨x, p, hx, run, lastEq⟩ := startsIn_extract charts r C z hz
    rw [lastEq]
    exact h x p hx run

end Q476.CurveRelation
