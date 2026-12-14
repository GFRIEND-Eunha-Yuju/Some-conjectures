import Q476.CurveBivariateCode
import Q476.CurveBivariateCheck

namespace Q476.CurveBivariate

open Q476.Algo Q476.CurveBranchSearch

variable {L : Type*} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] {D N d : ℕ}

abbrev Word (L : Type*) (d : ℕ) :=
  Fin d × ℕ × ℕ × List (List L) × List (List L) × List L

def cutoff (code : L → ℕ) (p q : Table L D N) (S : List L) : ℕ :=
  max (cost code p q + 12) (S.toFinset.sup code)

def trial (code : L → ℕ) (charts : List (Fin d → PolyExpr (Fin d) L))
    (j r : ℕ) (C H : DNF (Fin d) L) (x : NormalPoint L d)
    (i : Fin d) (p q : Table L D N) (S : List L) (n : ℕ) : Bool :=
  decide (4*D+16 ≤ N) &&
    seed code charts j x i (cutoff code p q S) n &&
    stepTest charts (j*3) C i p q S &&
    targetTest charts r C H i S

theorem step_block (charts : List (Fin d → PolyExpr (Fin d) L)) (j : ℕ)
    (x : ℕ → NormalPoint L d)
    (run : ∀ n, partialIterate (projectiveStep charts) j (x n) = some (x (n+1)))
    (n k : ℕ) :
    partialIterate (projectiveStep charts) (j*k) (x n) = some (x (n+k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, partialIterate_add, ih, ← Nat.add_assoc]
    exact run _

theorem triple_tail (h : ℕ → ℕ) (B n : ℕ) (init : ∀ l < 3, B < h (n+l))
    (grow : ∀ m, B < h m → B < h (m+3)) :
    ∀ m ≥ n, B < h m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases early : m < n+3
    · simpa only [Nat.add_sub_of_le hm] using init (m-n) (by omega)
    · have high := ih (m-3) (by omega) (by omega)
      simpa only [Nat.sub_add_cancel (show 3 ≤ m by omega)] using grow (m-3) high

theorem safe (code : L → ℕ) (accurate : Accurate code)
    (charts : List (Fin d → PolyExpr (Fin d) L))
    (j r : ℕ) (C H : DNF (Fin d) L) (x z : ℕ → NormalPoint L d)
    (inside : ∀ n, DNF.Holds C (x n).val)
    (run : ∀ n, partialIterate (projectiveStep charts) j (x n) = some (x (n+1)))
    (project : ∀ n, partialIterate (projectiveStep charts) r (x n) = some (z n))
    (i : Fin d) (p q : Table L D N) (S : List L) (n : ℕ)
    (ok : trial code charts j r C H (x 0) i p q S n = true) :
    ∀ m ≥ n, ¬ DNF.Holds H (z m).val := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, seed_iff code charts j x run,
    stepTest_iff, targetTest_iff] at ok
  obtain ⟨⟨⟨slope, init⟩, step⟩, hit⟩ := ok
  have avoids (m : ℕ) (high : cutoff code p q S < code ((x m).val i)) :
      (x m).val i ∉ S := by
    intro mem
    exact (not_lt_of_ge ((Finset.le_sup (f := code) (List.mem_toFinset.mpr mem)).trans
      (le_max_right _ _))) high
  have high : ∀ m ≥ n, cutoff code p q S < code ((x m).val i) := by
    refine triple_tail (fun m => code ((x m).val i)) _ n init ?_
    intro m hm
    have valid := (step _ _ (inside m) (step_block charts j x run m 3)).resolve_left
      (avoids m hm)
    exact hm.trans (crossing code accurate p q slope _ _ valid
      ((le_max_left _ _).trans_lt hm))
  intro m hm h
  exact avoids m (high m hm) (hit _ _ (inside m) (project m) h)

def verifier (code : L → ℕ) (accurate : Accurate code) : Verifier L d where
  check charts j r C H x m n :=
    match Encodable.decode (α := Word L d) m with
    | none => false
    | some (i,D,N,p,q,S) =>
      trial code charts j r C H x i (read D N p) (read D N q) S n
  safe charts j r C H x z inside run project m n ok := by
    cases eq : Encodable.decode (α := Word L d) m with
    | none => simp [eq] at ok
    | some word =>
      obtain ⟨i,D,N,p,q,S⟩ := word
      simp only [eq] at ok
      exact safe code accurate charts j r C H x z inside run project i
        (read D N p) (read D N q) S n ok

theorem submitted (code : L → ℕ) (accurate : Accurate code)
    (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ) (C H : DNF (Fin d) L)
    (x : NormalPoint L d) (i : Fin d) (p q : Table L D N) (S : List L) (n : ℕ)
    (ok : trial code charts j r C H x i p q S n = true) :
    ∃ m n, (verifier code accurate).check charts j r C H x m n = true := by
  refine ⟨Encodable.encode ((i,D,N,write p,write q,S) : Word L d), n, ?_⟩
  simp only [verifier, Encodable.encodek, read_write, ok]

end Q476.CurveBivariate
