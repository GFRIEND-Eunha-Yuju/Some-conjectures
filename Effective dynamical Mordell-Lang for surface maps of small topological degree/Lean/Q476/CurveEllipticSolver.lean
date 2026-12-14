import Q476.CurveModels
import Q476.CurveParallelogram
import Q476.CurveElliptic
import Q476.AlgoCode

/-! An integer test for finite targets on an elliptic curve. -/

namespace Q476.CurveEllipticSolver

open WeierstrassCurve Q476.Algo Q476.CurveModels

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]
variable {W : Affine K} [W.IsElliptic]

noncomputable def rounded (code : W.Point → ℕ) (P : W.Point) : ℝ :=
  (code P : ℝ) * Real.log 2

def Accurate (code : W.Point → ℕ) : Prop :=
  ∀ P, P.naiveHeight ≤ rounded code P ∧ rounded code P ≤ P.naiveHeight + 2

private theorem mono {i j : ℕ} (h : i ≤ j) :
    (i : ℝ) * Real.log 2 ≤ (j : ℝ) * Real.log 2 :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Real.log_nonneg (by norm_num))

theorem rounded_shift (code : W.Point → ℕ) (accurate : Accurate code)
    (B : ℕ) (bound : CurveParallelogram.error W ≤ (B : ℝ) * Real.log 2) (P R : W.Point) :
    3 / 2 * rounded code P - (((B + code R : ℕ) : ℝ) * Real.log 2 + 3)
      ≤ rounded code ((2 : ℕ) • P + R) := by
  rw [Nat.cast_add, add_mul]
  have low := (accurate R).1
  unfold rounded at low
  linarith only [(accurate P).2, (accurate ((2 : ℕ) • P + R)).1,
    CurveParallelogram.double_shift W P R, CurveParallelogram.nonneg W P, low, bound]

def limit (code : W.Point → ℕ) (B : ℕ) (Q S : W.Point) (target : Finset W.Point) : ℕ :=
  max (2 * (B + max (code (-Q)) (code (-Q + S))) + 12) (target.sup code)

def test (code : W.Point → ℕ) (B : ℕ) (Q S : W.Point) (target : Finset W.Point)
    (n : ℕ) : Bool := decide (limit code B Q S target < code (Q + n • S))

theorem evidence [DecidableEq W.Point] (code : W.Point → ℕ) (accurate : Accurate code)
    (B : ℕ) (bound : CurveParallelogram.error W ≤ (B : ℝ) * Real.log 2)
    (Q S : W.Point) (target : Finset W.Point) :
    HeightEvidence (fun n : ℕ => Q + n • S) (fun z => decide (z ∈ target))
      (test code B Q S target) := by
  let m := B + max (code (-Q)) (code (-Q + S))
  refine ⟨rounded code, (m : ℝ) * Real.log 2 + 3,
    (limit code B Q S target : ℝ) * Real.log 2, ?_, ?_, ?_, ?_, Or.inr ?_⟩
  · intro T
    exact (Affine.finite_naiveHeight_le W T).subset fun z low => (accurate z).1.trans low
  · intro n hit
    have mem : Q + n • S ∈ target := of_decide_eq_true hit
    exact mono ((Finset.le_sup (f := code) mem).trans (le_max_right _ _))
  · intro n
    simp only [test, decide_eq_true_eq, rounded,
      mul_lt_mul_iff_left₀ (Real.log_pos (show (1 : ℝ) < 2 by norm_num)), Nat.cast_lt]
  · have lower := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at lower
    have high := mono (show 2 * m + 12 ≤ limit code B Q S target from le_max_left _ _)
    push_cast at high
    linarith only [lower, high]
  · have shift (P R : W.Point) (le : B + code R ≤ m) :
        3 / 2 * rounded code P - ((m : ℝ) * Real.log 2 + 3) ≤
          rounded code ((2 : ℕ) • P + R) := by
      linarith only [mono le, rounded_shift code accurate B bound P R]
    intro n
    dsimp only
    constructor
    · rw [← CurveTranslation.add_even Q S n]
      simpa only [sub_eq_add_neg] using
        shift (Q + n • S) (-Q) (by unfold m; omega)
    · rw [← CurveTranslation.add_odd Q S n]
      simpa only [sub_eq_add_neg, add_assoc] using
        shift (Q + n • S) (-Q + S) (by unfold m; omega)

variable [DecidableEq W.Point]

def model (u : W.Point → W.Point)
    (translated : ∀ z, u^[12] z = z + u^[12] 0)
    (code : W.Point → ℕ) (accurate : Accurate code)
    (B : ℕ) (bound : CurveParallelogram.error W ≤ (B : ℝ) * Real.log 2)
    (Q : W.Point) (target : Finset W.Point) :
    Model u Q (fun z => decide (z ∈ target)) := by
  refine Model.elliptic (fun r => test code B (u^[r] Q) (u^[12] 0) target) ?_
  intro r _
  have eq : (fun n : ℕ => u^[12 * n + r] Q) =
      (fun n : ℕ => u^[r] Q + n • u^[12] 0) := by
    funext n
    exact CurveTranslation.translation_residue u (u^[12] 0) translated Q r n
  rw [eq]
  exact evidence code accurate B bound (u^[r] Q) (u^[12] 0) target

def solve {C : VariableChange K} (fixed : C • W = W)
    (offset : W.Point) (code : W.Point → ℕ) (accurate : Accurate code)
    (B : ℕ) (bound : CurveParallelogram.error W ≤ (B : ℝ) * Real.log 2)
    (Q : W.Point) (target : Finset W.Point) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔
      (CurveElliptic.affineMap fixed offset)^[n] Q ∈ target} := by
  let answer := (model (CurveElliptic.affineMap fixed offset)
    (CurveElliptic.affineMap_twelfth fixed offset) code accurate B bound Q target).solve
  exact ⟨answer.val, fun n => (answer.property n).trans (by simp)⟩

end Q476.CurveEllipticSolver
