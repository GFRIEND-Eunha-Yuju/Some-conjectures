import Q476.CurveRelationCheck
import Q476.CurveBranchSearch

/-! Conditional propagation on a dense open. The test restarts on the
actual orbit at the proposed cutoff. Before that index it needs no chart. -/

namespace Q476.CurveTail

open Q476.Algo Q476.CurveRelation Q476.CurveRelationCheck

variable {L Z : Type*} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] {d e : ℕ}

def guarded (F : DNF (Fin e ⊕ Fin e) L) (A : DNF (Fin e) L) :=
  DNF.inter F (DNF.rename Sum.inl (DNF.compl A))

theorem guarded_iff (F : DNF (Fin e ⊕ Fin e) L) (A : DNF (Fin e) L)
    (y w : Fin e → L) :
    DNF.Holds (guarded F A) (Sum.elim y w) ↔
      DNF.Holds F (Sum.elim y w) ∧ ¬ DNF.Holds A y := by
  simp only [guarded, DNF.holds_inter, DNF.holds_rename, DNF.holds_compl, Sum.elim_inl]

def check (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ)
    (C H : DNF (Fin d) L) (x : NormalPoint L d)
    (point : Z → Fin e → L) (F : DNF (Fin e ⊕ Fin e) L)
    (R : DNF (Fin d ⊕ Fin e) L) (z : Z) (S : List Z) (N : ℕ) : Bool :=
  match partialIterate (projectiveStep charts) (j * N) x with
  | none => false
  | some P => holds R (Sum.elim P.val (point z)) &&
      forward charts j C R (guarded F (listed point S)) &&
      targets charts r C R H (listed point S)

theorem at_index (charts : List (Fin d → PolyExpr (Fin d) L)) (j : ℕ)
    (x : ℕ → NormalPoint L d)
    (run : ∀ n, partialIterate (projectiveStep charts) j (x n) = some (x (n + 1)))
    (n : ℕ) :
    partialIterate (projectiveStep charts) (j * n) (x 0) = some (x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, partialIterate_add, ih]
    exact run n

theorem sound (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ)
    (C H : DNF (Fin d) L) (x p : ℕ → NormalPoint L d)
    (inside : ∀ n, DNF.Holds C (x n).val)
    (run : ∀ n, partialIterate (projectiveStep charts) j (x n) = some (x (n + 1)))
    (project : ∀ n, partialIterate (projectiveStep charts) r (x n) = some (p n))
    (point : Z → Fin e → L) (inj : Function.Injective point)
    (F : DNF (Fin e ⊕ Fin e) L) (f : Z → Z)
    (graph : ∀ y, DNF.Holds F (Sum.elim (point y) (point (f y))))
    (R : DNF (Fin d ⊕ Fin e) L) (z : Z) (S : List Z) (s N : ℕ) (hs : s ≤ N)
    (escape : ∀ m ≥ N - s, f^[m] z ∉ S)
    (passed : check charts j r C H (x 0) point F R (f^[N-s] z) S N = true) :
    ∀ n ≥ N, ¬ DNF.Holds H (p n).val := by
  rw [check, at_index charts j x run N] at passed
  simp only [Bool.and_eq_true, holds_iff, forward_iff, targets_iff] at passed
  have miss (n : ℕ) (hn : N ≤ n) :
      ¬ DNF.Holds (listed point S) (point (f^[n-s] z)) :=
    mt (listed_iff point inj S _).mp (escape _ (Nat.sub_le_sub_right hn s))
  have related (n : ℕ) (hn : N ≤ n) :
      DNF.Holds R (Sum.elim (x n).val (point (f^[n-s] z))) := by
    induction n, hn using Nat.le_induction with
    | base => exact passed.1.1
    | succ n hn ih =>
      rw [show n + 1 - s = n - s + 1 by omega, Function.iterate_succ_apply']
      exact passed.1.2 _ _ _ _ (inside n) (run n) ih
        ((guarded_iff _ _ _ _).mpr ⟨graph _, miss n hn⟩)
  intro n hn hit
  exact miss n hn (passed.2 _ _ _ (inside n) (project n) (related n hn) hit)

abbrev Points (C : DNF (Fin d) L) := {x : NormalPoint L d // DNF.Holds C x.val}

def Good (charts : List (Fin d → PolyExpr (Fin d) L)) (j : ℕ) (C : DNF (Fin d) L)
    (t : Points C → Z) (f : Z → Z) (P : Points C) : Prop :=
  ∀ Q : Points C, partialIterate (projectiveStep charts) j P.val = some Q.val →
    t Q = f (t P)

theorem realize (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ)
    (C H : DNF (Fin d) L) (x : ℕ → Points C)
    (run : ∀ n, partialIterate (projectiveStep charts) j (x n).val = some (x (n + 1)).val)
    (into : ∀ P : Points C, ∀ Q, partialIterate (projectiveStep charts) j P.val = some Q →
      DNF.Holds C Q.val)
    (point : Z → Fin e → L) (inj : Function.Injective point)
    (F : DNF (Fin e ⊕ Fin e) L) (f : Z → Z)
    (graph : ∀ z y, DNF.Holds F (Sum.elim (point z) y) ↔ y = point (f z))
    (t : Points C → Z) (R : DNF (Fin d ⊕ Fin e) L)
    (image : ∀ P : Points C, ∀ y,
      DNF.Holds R (Sum.elim P.val.val y) ↔ point (t P) = y)
    (S : List Z)
    (law : ∀ P : Points C, t P ∉ S → Good charts j C t f P)
    (cover : ∀ P : Points C, ∀ p, partialIterate (projectiveStep charts) r P.val = some p →
      DNF.Holds H p.val → t P ∈ S)
    (N : ℕ) :
    check charts j r C H (x 0).val point F R (t (x N)) S N = true := by
  rw [check, at_index charts j (fun n => (x n).val) run N]
  simp only [Bool.and_eq_true, holds_iff, forward_iff, targets_iff]
  refine ⟨⟨(image (x N) _).mpr rfl, ?_⟩, ?_⟩
  · intro P Q y w hp move rel trans
    let a : Points C := ⟨P, hp⟩
    let b : Points C := ⟨Q, into a Q move⟩
    have hy := (image a y).mp rel
    obtain ⟨transition, outside⟩ := (guarded_iff _ _ _ _).mp trans
    rw [← hy] at transition outside
    have miss := mt (listed_iff point inj S _).mpr outside
    apply (image b w).mpr
    rw [law a miss b move, (graph _ _).mp transition]
  · intro P p y hp move rel hit
    let a : Points C := ⟨P, hp⟩
    rw [← (image a y).mp rel]
    exact (listed_iff point inj S _).mpr (cover a p move hit)

end Q476.CurveTail
