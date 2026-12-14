import Q476.CurveEllipticDescent
import Q476.CurveEllipticSolver

/-! Elliptic translation over an algebraic extension of the rationals.
The test computes a single integer cutoff and checks the interval [N,2N).
Only the starting point and the translation vector need to descend for
Northcott. In particular the target coordinates can lie in other fields. -/

namespace Q476.CurveEllipticEscape

open WeierstrassCurve

variable {L : Type*} [Field L]

def value {W : Affine L} (code : L → ℕ) : W.Point → ℕ
  | .zero => 0
  | .some x _ _ => code x

variable [DecidableEq L]

def check (code : L → ℕ) (E0 : WeierstrassCurve L → ℕ)
    (W : WeierstrassCurve L) (Q T : W.toAffine.Point) (S : List W.toAffine.Point)
    (N : ℕ) : Bool :=
  let cutoff := CurveEllipticSolver.limit (value code) (E0 W) Q T S.toFinset
  CurveDoubling.block (fun n => decide (cutoff < value code (Q + n • T))) N

private theorem orbit_eq {G : Type*} [AddMonoid G] (Q T : G) (n : ℕ) :
    (fun P => P + T)^[n] Q = Q + n • T := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, add_nsmul, one_nsmul, add_assoc]

private theorem point_estimate {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (code : L → ℕ) (f : K →+* L) {W₀ : WeierstrassCurve K} {W : WeierstrassCurve L}
    (eq : W₀.map f = W) (scale : ℝ)
    (estimate : ∀ x : K, scale * Height.logHeight₁ x ≤ (code (f x) : ℝ) ∧
      (code (f x) : ℝ) ≤ scale * Height.logHeight₁ x + 4)
    (P : W₀.toAffine.Point) :
    scale * P.naiveHeight ≤ (value code (CurveEllipticBaseChange.map f eq P) : ℝ) ∧
    (value code (CurveEllipticBaseChange.map f eq P) : ℝ) ≤ scale * P.naiveHeight + 4 := by
  cases P with
  | zero =>
    have h0 : (0 : W₀.toAffine.Point).naiveHeight = 0 := by
      simp [Affine.Point.naiveHeight, Affine.Point.xRep]
    change scale * (0 : W₀.toAffine.Point).naiveHeight ≤ (↑(0 : ℕ) : ℝ) ∧
      (↑(0 : ℕ) : ℝ) ≤ scale * (0 : W₀.toAffine.Point).naiveHeight + 4
    rw [h0]
    norm_num
  | some x y h =>
    rw [Affine.Point.naiveHeight_eq_logHeight₁]
    exact estimate x

variable [Algebra ℚ L]

/-- One positive scale per finite subfield. It absorbs both the field
degree and the choice of logarithm base. The error and point estimates
on a model use the same scale. -/
def Accurate (code : L → ℕ) (E0 : WeierstrassCurve L → ℕ) : Prop :=
  ∀ (E : IntermediateField ℚ L) (finite : FiniteDimensional ℚ E),
    let : NumberField E := CurveFieldDescent.numberField E finite
    ∃ scale : ℝ, 0 < scale ∧
      (∀ x : E, scale * Height.logHeight₁ x ≤ (code (x : L) : ℝ) ∧
        (code (x : L) : ℝ) ≤ scale * Height.logHeight₁ x + 4) ∧
      ∀ (W₀ : WeierstrassCurve E) [W₀.IsElliptic],
        scale * CurveParallelogram.error W₀.toAffine ≤ (E0 (W₀.baseChange L) : ℝ)

variable [Algebra.IsAlgebraic ℚ L]

set_option maxHeartbeats 750000 in
theorem double_shift (code : L → ℕ) (E0 : WeierstrassCurve L → ℕ)
    (accurate : Accurate code E0) (W : WeierstrassCurve L) [W.IsElliptic]
    (P R : W.toAffine.Point) :
    3 / 2 * (value code P : ℝ) - ((E0 W : ℝ) + (value code R : ℝ) + 6) ≤
      (value code ((2 : ℕ) • P + R) : ℝ) := by
  obtain ⟨E, finite, W₀, elliptic, eq, w, hP, hR, _, _⟩ :=
    CurveEllipticDescent.exists_descent W P R ∅
  let : NumberField E := CurveFieldDescent.numberField E finite
  obtain ⟨scale, pos, estimate, error⟩ := accurate E finite
  have estimates := point_estimate code (algebraMap E L) (W₀ := W₀) eq scale estimate
  have source := (estimates (w P)).2
  have shift := (estimates (w R)).1
  have dest := (estimates ((2 : ℕ) • w P + w R)).1
  rw [hP] at source
  rw [hR] at shift
  rw [map_add, map_nsmul, hP, hR] at dest
  have coeff := error W₀
  rw [eq] at coeff
  have growth := mul_le_mul_of_nonneg_left
    (CurveParallelogram.double_shift W₀.toAffine (w P) (w R)) pos.le
  have nonneg := mul_nonneg pos.le (CurveParallelogram.nonneg W₀.toAffine (w P))
  linarith only [source, shift, dest, coeff, growth, nonneg]

set_option maxHeartbeats 750000 in
theorem eventual (code : L → ℕ) (E0 : WeierstrassCurve L → ℕ)
    (accurate : Accurate code E0) (W : WeierstrassCurve L) [W.IsElliptic]
    (Q T : W.toAffine.Point)
    (inj : Function.Injective (fun n : ℕ => (fun P => P + T)^[n] Q)) (B : ℕ) :
    ∃ M : ℕ, ∀ n ≥ M, B < value code (Q + n • T) := by
  obtain ⟨E, finite, W₀, _, eq, w, hQ, hT, _, _⟩ :=
    CurveEllipticDescent.exists_descent W Q T ∅
  let : NumberField E := CurveFieldDescent.numberField E finite
  obtain ⟨scale, pos, estimate, _⟩ := accurate E finite
  have recover (n : ℕ) : CurveEllipticBaseChange.map (algebraMap E L) eq (w Q + n • w T) =
      (fun P => P + T)^[n] Q := by
    rw [map_add, map_nsmul, hQ, hT, orbit_eq]
  have distinct : Function.Injective (fun n : ℕ => w Q + n • w T) := by
    intro i j same
    exact inj ((recover i).symm.trans
      ((congrArg (CurveEllipticBaseChange.map (algebraMap E L) eq) same).trans (recover j)))
  obtain ⟨M, high⟩ := CurveDegree.northcott_eventually_gt (fun n : ℕ => w Q + n • w T)
    (fun P => P.naiveHeight) (Affine.finite_naiveHeight_le W₀.toAffine) distinct ((B : ℝ) / scale)
  refine ⟨M, ?_⟩
  intro n hn
  have lower := (point_estimate code (algebraMap E L) (W₀ := W₀) eq scale estimate
    (w Q + n • w T)).1
  rw [recover, orbit_eq] at lower
  have crossed := (div_lt_iff₀ pos).mp (high n hn)
  rw [mul_comm] at crossed
  exact_mod_cast crossed.trans_le lower

set_option maxHeartbeats 750000 in
theorem safe (code : L → ℕ) (E0 : WeierstrassCurve L → ℕ)
    (accurate : Accurate code E0) (W : WeierstrassCurve L) [W.IsElliptic]
    (Q T : W.toAffine.Point) (S : List W.toAffine.Point) (N : ℕ)
    (h : check code E0 W Q T S N = true) :
    ∀ n ≥ N, (fun P => P + T)^[n] Q ∉ S := by
  let cutoff := CurveEllipticSolver.limit (value code) (E0 W) Q T S.toFinset
  change CurveDoubling.block (fun n => decide (cutoff < value code (Q + n • T))) N = true at h
  obtain ⟨positive, seed⟩ := (CurveDoubling.block_iff _ N).mp h
  have grow (P R : W.toAffine.Point) (high : cutoff < value code P)
      (small : 2 * (E0 W + value code R) + 12 ≤ cutoff) :
      cutoff < value code ((2 : ℕ) • P + R) := by
    have bound : (↑(2 * (E0 W + value code R) + 12 : ℕ) : ℝ) ≤ (cutoff : ℝ) :=
      Nat.cast_le.mpr small
    have strict : (cutoff : ℝ) < (value code P : ℝ) := Nat.cast_lt.mpr high
    push_cast at bound
    have crossed : (cutoff : ℝ) < (value code ((2 : ℕ) • P + R) : ℝ) := by
      linarith only [strict, bound, double_shift code E0 accurate W P R]
    exact_mod_cast crossed
  have tail : ∀ n ≥ N, cutoff < value code (Q + n • T) := by
    refine CurveDoubling.binary_tail (fun n => cutoff < value code (Q + n • T))
      positive (fun n hn lt => of_decide_eq_true (seed n hn lt)) ?_
    intro n high
    constructor
    · rw [← CurveTranslation.add_even Q T n, sub_eq_add_neg]
      exact grow _ _ high (by unfold cutoff CurveEllipticSolver.limit; omega)
    · rw [← CurveTranslation.add_odd Q T n, sub_eq_add_neg, add_assoc]
      exact grow _ _ high (by unfold cutoff CurveEllipticSolver.limit; omega)
  intro n hn hit
  rw [orbit_eq] at hit
  have mem : Q + n • T ∈ S.toFinset := List.mem_toFinset.mpr hit
  exact (not_lt_of_ge ((Finset.le_sup (f := value code) mem).trans
    (le_max_right _ _))) (tail n hn)

theorem complete (code : L → ℕ) (E0 : WeierstrassCurve L → ℕ)
    (accurate : Accurate code E0) (W : WeierstrassCurve L) [W.IsElliptic]
    (Q T : W.toAffine.Point) (S : List W.toAffine.Point)
    (inj : Function.Injective (fun n : ℕ => (fun P => P + T)^[n] Q)) :
    ∃ N, check code E0 W Q T S N = true := by
  let cutoff := CurveEllipticSolver.limit (value code) (E0 W) Q T S.toFinset
  obtain ⟨M, high⟩ := eventual code E0 accurate W Q T inj cutoff
  exact CurveDoubling.block_exists (fun n => decide (cutoff < value code (Q + n • T)))
    ⟨M, fun n hn => decide_eq_true (high n hn)⟩

end Q476.CurveEllipticEscape
