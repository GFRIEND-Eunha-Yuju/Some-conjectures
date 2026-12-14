import Q472.FieldModel.Spectrum
import Q472.Presentation.Jobs
import Q472.Recovery

/-! A frozen index uses the identity operator. Bound all four periods
before freezing, since replacing an operator may change the field. -/

namespace Q472.Prefix
open Presentation
open Q472.Spectrum.Integer

variable {d : ℕ}

abbrev Operator (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

def period (A B : Operator d) : ℕ :=
  step (FieldModel.Model.dimension A B)

def cutoff (A B : Operator d) : ℕ :=
  max (max (period A B) (period A 1)) (max (period 1 B) (period (1 : Operator d) 1)) *
    Fintype.card (Fin d)

def matrix (A : Operator d) : Option ℕ → Operator d
  | none => A
  | some _ => 1

def vector (A : Operator d) (x : Fin d → ℤ) : Option ℕ → Fin d → ℤ
  | none => x
  | some i => (A ^ i).mulVec x

theorem dominates (A B : Operator d) (a b : Option ℕ) :
    period (matrix A a) (matrix B b) * Fintype.card (Fin d) ≤ cutoff A B := by
  unfold cutoff
  apply Nat.mul_le_mul_right
  cases a <;> cases b <;> simp only [matrix] <;> omega

def modes (N : ℕ) : List (Option ℕ) := none :: (List.range N).map some

def mode (N i : ℕ) : Option ℕ := if i < N then some i else none

theorem mem_modes (N i : ℕ) : mode N i ∈ modes N := by
  by_cases h : i < N <;> simp [mode, modes, h]

theorem forward (A : Operator d) (x : Fin d → ℤ) (i N e : ℕ)
    (h : step e * Fintype.card (Fin d) ≤ N) :
    ∃ r < step e, ∃ n : ℕ, (A ^ i).mulVec x =
      (matrix A (mode N i) ^ (step e * (n + Fintype.card (Fin d)) + r)).mulVec
        (vector A x (mode N i)) := by
  by_cases hi : i < N
  · exact ⟨0, step_pos _, 0, by simp [mode, hi, matrix, vector]⟩
  obtain ⟨r,hr,n,hn⟩ := coverage e _ i (le_trans h (Nat.le_of_not_gt hi))
  refine ⟨r, hr, n, ?_⟩
  simp only [mode, if_neg hi, matrix, vector]
  rw [hn]

theorem backward (A : Operator d) (x : Fin d → ℤ) (a : Option ℕ) (n : ℕ) :
    ∃ i : ℕ, (A ^ i).mulVec x = (matrix A a ^ n).mulVec (vector A x a) := by
  cases a with
  | none => exact ⟨n, rfl⟩
  | some i => exact ⟨i, by simp [matrix, vector]⟩

def subproblem (c : MatInstance d) (a b : Option ℕ) : MatInstance d :=
  ⟨matrix c.A a, matrix c.B b, vector c.A c.x a, vector c.B c.y b⟩

def Tail (c : MatInstance d) (r s : ℕ) : Prop :=
  ∃ n m : ℕ, c.Hit (period c.A c.B * (n + Fintype.card (Fin d)) + r)
    (period c.A c.B * (m + Fintype.card (Fin d)) + s)

def run (solve : MatInstance d → ℕ → ℕ → Bool) (c : MatInstance d) : Bool :=
  let choices := modes (cutoff c.A c.B)
  choices.any fun a => choices.any fun b =>
    let p := subproblem c a b
    let residues := List.range (period p.A p.B)
    residues.any fun r => residues.any fun s => solve p r s

theorem run_iff (solve : MatInstance d → ℕ → ℕ → Bool)
    (hs : ∀ p r s, solve p r s = true ↔ Tail p r s) (c : MatInstance d) :
    run solve c = true ↔ ∃ i j : ℕ, c.Hit i j := by
  simp only [run, List.any_eq_true, List.mem_range, hs]
  constructor
  · rintro ⟨a, _, b, _, r, _, s, _, n, m, he⟩
    let M := period (matrix c.A a) (matrix c.B b)
    obtain ⟨i, hi⟩ := backward c.A c.x a (M * (n + Fintype.card (Fin d)) + r)
    obtain ⟨j, hj⟩ := backward c.B c.y b (M * (m + Fintype.card (Fin d)) + s)
    exact ⟨i, j, hi.trans (Eq.trans he hj.symm)⟩
  · rintro ⟨i,j,h⟩
    let N := cutoff c.A c.B
    let e := FieldModel.Model.dimension (matrix c.A (mode N i)) (matrix c.B (mode N j))
    have hN : step e * Fintype.card (Fin d) ≤ N :=
      dominates c.A c.B (mode N i) (mode N j)
    obtain ⟨r,hr,n,hn⟩ := forward c.A c.x i N e hN
    obtain ⟨s,hs',m,hm⟩ := forward c.B c.y j N e hN
    exact ⟨mode N i, mem_modes N i, mode N j, mem_modes N j, r, hr, s, hs',
      n, m, hn.symm.trans (Eq.trans h hm)⟩

end Q472.Prefix
