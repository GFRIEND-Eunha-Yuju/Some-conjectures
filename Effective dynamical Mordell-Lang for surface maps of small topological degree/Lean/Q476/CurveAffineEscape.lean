import Q476.CurveDegree
import Q476.CurveFieldDescent
import Q476.CurveLinear

/-! A finite tail certificate for the affine action on the projective line.
The increment at a point y is (a - 1) * y + b. Successive increments
are multiplied by a. A hit therefore specifies a power of a, or a
candidate integer time when the action is a translation. -/

namespace Q476.CurveAffineEscape

variable {L : Type*} [Field L]

private theorem orbit (a b x : L) (n : ℕ) :
    ∃ y : L, (Option.map (fun t => a * t + b))^[n] (some x) = some y ∧
      (a - 1) * y + b = a ^ n * ((a - 1) * x + b) ∧
      (a = 1 → y = x + (n : L) * b) := by
  induction n with
  | zero => exact ⟨x, rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨y, value, diff, translation⟩ := ih
    refine ⟨a * y + b, ?_, ?_, ?_⟩
    · simp only [Function.iterate_succ_apply', value, Option.map_some]
    · calc
        _ = a * ((a - 1) * y + b) := by ring
        _ = _ := by rw [diff, pow_succ]; ring
    · intro h
      rw [translation h, h, Nat.cast_succ]
      ring

private def candidate (c : L →+ ℚ) (b x : L) (t : Option L) : ℕ :=
  CurveLinear.candidate c 0 (some ((t.getD 0 - x) / b))

variable [DecidableEq L]

def size (code : Lˣ → ℕ) (x : L) : ℕ :=
  if h : x ≠ 0 then code (Units.mk0 x h) else 0

private def targetSize (code : Lˣ → ℕ) (a b x : L) (t : Option L) : ℕ :=
  size code (((a - 1) * t.getD 0 + b) / ((a - 1) * x + b))

/-- Infinity and fixed starting points are handled by the repetition test.
Dummy values for infinite targets can only delay acceptance. -/
def check (code : Lˣ → ℕ) (c : L →+ ℚ) (a b : L) (z : Option L)
    (S : List (Option L)) (N : ℕ) : Bool :=
  match z with
  | none => false
  | some x =>
    if a = 0 ∨ (a - 1) * x + b = 0 then false
    else if a = 1 then decide (S.toFinset.sup (candidate c b x) < N)
    else decide (S.toFinset.sup (targetSize code a b x) + 4 < size code (a ^ N))

variable [Algebra ℚ L]

/-- The positive scale can account for the degree of the field and the
base of the logarithm. Only the subfield containing the multiplier is used. -/
def Accurate (code : Lˣ → ℕ) : Prop :=
  ∀ (E : IntermediateField ℚ L) (finite : FiniteDimensional ℚ E),
    letI : NumberField E := CurveFieldDescent.numberField E finite
    ∃ scale : ℝ, 0 < scale ∧ ∀ x : E, x ≠ 0 →
      scale * Height.logHeight₁ x ≤ (size code (x : L) : ℝ) ∧
      (size code (x : L) : ℝ) ≤ scale * Height.logHeight₁ x + 4

variable [Algebra.IsAlgebraic ℚ L]

private theorem powers (code : Lˣ → ℕ) (accurate : Accurate code) (a : L) (ha : a ≠ 0) :
    (∀ i j : ℕ, i ≤ j → size code (a ^ i) ≤ size code (a ^ j) + 4) ∧
    (Function.Injective (fun n : ℕ => a ^ n) →
      ∀ B : ℕ, ∃ N : ℕ, B < size code (a ^ N)) := by
  obtain ⟨E, finite, haE, _⟩ :=
    CurveFieldDescent.exists_descent a a (fun _ : Unit => (none : Option L)) () ∅
  letI : NumberField E := CurveFieldDescent.numberField E finite
  let u : E := ⟨a, haE⟩
  have hu : u ≠ 0 := fun h => ha (congrArg (fun x : E => (x : L)) h)
  have lift (n : ℕ) : ((u ^ n : E) : L) = a ^ n := map_pow E.val u n
  obtain ⟨scale, pos, estimate⟩ := accurate E finite
  have bounds (n : ℕ) :
      scale * Height.logHeight₁ (u ^ n) ≤ (size code (a ^ n) : ℝ) ∧
      (size code (a ^ n) : ℝ) ≤ scale * Height.logHeight₁ (u ^ n) + 4 := by
    simpa only [lift] using estimate (u ^ n) (pow_ne_zero n hu)
  constructor
  · intro i j hij
    have mono : scale * Height.logHeight₁ (u ^ i) ≤ scale * Height.logHeight₁ (u ^ j) := by
      rw [Height.logHeight₁_pow, Height.logHeight₁_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (Height.zero_le_logHeight₁ u)) pos.le
    exact_mod_cast (bounds i).2.trans (add_le_add (mono.trans (bounds j).1) le_rfl)
  · intro inj B
    have injE : Function.Injective (fun n : ℕ => u ^ n) := by
      intro i j h
      apply inj
      exact (lift i).symm.trans ((congrArg (fun x : E => (x : L)) h).trans (lift j))
    obtain ⟨N, high⟩ := CurveDegree.northcott_eventually_gt (fun n : ℕ => u ^ n)
      Height.logHeight₁ (NumberField.finite_setOfPred_logHeight₁_le E) injE ((B : ℝ) / scale)
    refine ⟨N, ?_⟩
    have crossed := (div_lt_iff₀ pos).mp (high N le_rfl)
    rw [mul_comm] at crossed
    exact_mod_cast crossed.trans_le (bounds N).1

theorem safe (code : Lˣ → ℕ) (accurate : Accurate code) (c : L →+ ℚ) (hc : c 1 ≠ 0)
    (a b : L) (z : Option L) (S : List (Option L)) (N : ℕ)
    (h : check code c a b z S N = true) :
    ∀ n ≥ N, (Option.map (fun y => a * y + b))^[n] z ∉ S := by
  cases z with
  | none => simp [check] at h
  | some x =>
    by_cases fixed : a = 0 ∨ (a - 1) * x + b = 0
    · rw [check, if_pos fixed] at h
      contradiction
    have ha : a ≠ 0 := fun e => fixed (Or.inl e)
    have hx : (a - 1) * x + b ≠ 0 := fun e => fixed (Or.inr e)
    intro n hn hit
    obtain ⟨y, value, diff, translation⟩ := orbit a b x n
    rw [value] at hit
    have mem : some y ∈ S.toFinset := List.mem_toFinset.mpr hit
    by_cases h1 : a = 1
    · rw [check, if_neg fixed, if_pos h1, decide_eq_true_eq] at h
      have hb : b ≠ 0 := by simpa [h1] using hx
      have time : candidate c b x (some y) = n := by
        change CurveLinear.candidate c 0 (some ((y - x) / b)) = n
        rw [translation h1, add_sub_cancel_left, mul_div_cancel_right₀ _ hb]
        simpa only [zero_add] using CurveLinear.candidate_on_orbit c hc 0 n
      have upper := Finset.le_sup (f := candidate c b x) mem
      rw [time] at upper
      exact (not_lt_of_ge (hn.trans upper)) h
    · rw [check, if_neg fixed, if_neg h1, decide_eq_true_eq] at h
      have ratio : targetSize code a b x (some y) = size code (a ^ n) := by
        change size code (((a - 1) * y + b) / ((a - 1) * x + b)) = _
        rw [diff, mul_div_cancel_right₀ _ hx]
      have upper := Finset.le_sup (f := targetSize code a b x) mem
      rw [ratio] at upper
      exact (not_lt_of_ge (((powers code accurate a ha).1 N n hn).trans
        (Nat.add_le_add_right upper 4))) h

theorem complete (code : Lˣ → ℕ) (accurate : Accurate code) (c : L →+ ℚ) (hc : c 1 ≠ 0)
    (a b : L) (z : Option L) (S : List (Option L)) (ha : a ≠ 0)
    (inj : Function.Injective (fun n : ℕ => (Option.map (fun y => a * y + b))^[n] z)) :
    ∃ N, check code c a b z S N = true := by
  clear hc
  have moved : (Option.map (fun y => a * y + b)) z ≠ z := by
    intro eq
    exact (one_ne_zero : (1 : ℕ) ≠ 0) (@inj 1 0 eq)
  cases z with
  | none => exact (moved rfl).elim
  | some x =>
    have fixed : ¬(a = 0 ∨ (a - 1) * x + b = 0) := by
      rintro (h | h)
      · exact ha h
      · apply moved
        change some (a * x + b) = some x
        apply congrArg some
        linear_combination h
    by_cases h1 : a = 1
    · refine ⟨S.toFinset.sup (candidate c b x) + 1, ?_⟩
      rw [check, if_neg fixed, if_pos h1, decide_eq_true_eq]
      exact Nat.lt_succ_self _
    have distinct : Function.Injective (fun n : ℕ => a ^ n) := by
      intro i j same
      change a ^ i = a ^ j at same
      obtain ⟨y, hy, dy, _⟩ := orbit a b x i
      obtain ⟨w, hw, dw, _⟩ := orbit a b x j
      rw [same] at dy
      have eq : y = w := mul_left_cancel₀ (sub_ne_zero.mpr h1)
        (add_right_cancel (dy.trans dw.symm))
      exact inj (hy.trans ((congrArg some eq).trans hw.symm))
    obtain ⟨N, high⟩ := (powers code accurate a ha).2 distinct
      (S.toFinset.sup (targetSize code a b x) + 4)
    refine ⟨N, ?_⟩
    rw [check, if_neg fixed, if_neg h1, decide_eq_true_eq]
    exact high

end Q476.CurveAffineEscape
