import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-! An iterated shift difference annihilates a polynomial times a geometric sequence. -/
namespace Q474.Arithmetic

variable {K : Type*} [Field K]

def shiftDiff (a : K) (f : ℕ → K) : ℕ → K := fun n => f (n + 1) - a * f n

def ShiftKilled (a : K) (f : ℕ → K) : Prop := ∃ d : ℕ, (shiftDiff a)^[d] f = 0

theorem shiftDiff_zero (a : K) : shiftDiff a 0 = 0 := by
  funext n
  simp [shiftDiff]

theorem shiftDiff_add (a : K) (f g : ℕ → K) :
    shiftDiff a (f + g) = shiftDiff a f + shiftDiff a g := by
  funext n
  simp only [shiftDiff, Pi.add_apply]
  ring

theorem shiftDiff_iterate_add (a : K) (d : ℕ) (f g : ℕ → K) :
    (shiftDiff a)^[d] (f + g) = (shiftDiff a)^[d] f + (shiftDiff a)^[d] g := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [Function.iterate_succ_apply', ih, shiftDiff_add]

theorem ShiftKilled.add {a : K} {f g : ℕ → K} (hf : ShiftKilled a f) (hg : ShiftKilled a g) :
    ShiftKilled a (f + g) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  have hf' : (shiftDiff a)^[d + e] f = 0 := by
    rw [Nat.add_comm, Function.iterate_add_apply, hd, Function.iterate_fixed (shiftDiff_zero a)]
  refine ⟨d + e, ?_⟩
  rw [shiftDiff_iterate_add, hf', Function.iterate_add_apply, he,
    Function.iterate_fixed (shiftDiff_zero a), zero_add]

theorem shiftDiff_iterate_shift (a : K) (d : ℕ) (f : ℕ → K) :
    (shiftDiff a)^[d] (fun n => f (n + 1)) = fun n => (shiftDiff a)^[d] f (n + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    funext n
    rw [Function.iterate_succ_apply']
    rfl

/-- Multiplication by the index increases the order of annihilation by at most one. -/
theorem shiftDiff_index_mul {a : K} (d : ℕ) {f : ℕ → K} (hf : (shiftDiff a)^[d] f = 0) :
    (shiftDiff a)^[d + 1] (fun n => (n : K) * f n) = 0 := by
  induction d generalizing f with
  | zero =>
    change f = 0 at hf
    subst f
    simp only [Pi.zero_apply, mul_zero]
    exact shiftDiff_zero a
  | succ d ih =>
    have h : shiftDiff a (fun n => (n : K) * f n) =
        (fun n : ℕ => (n : K) * shiftDiff a f n) + (fun n => f (n + 1)) := by
      funext n
      simp only [Pi.add_apply, shiftDiff, Nat.cast_add, Nat.cast_one]
      ring
    have h' : (shiftDiff a)^[d] (shiftDiff a f) = 0 := hf
    rw [Function.iterate_succ_apply, h, shiftDiff_iterate_add, ih h',
      shiftDiff_iterate_shift, hf, zero_add]
    rfl

theorem ShiftKilled.index_mul {a : K} {f : ℕ → K} (hf : ShiftKilled a f) :
    ShiftKilled a (fun n => (n : K) * f n) := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨d + 1, shiftDiff_index_mul d hd⟩

theorem polynomial_shiftKilled (a : K) (P : Polynomial K) :
    ShiftKilled a (fun n => P.eval (n : K) * a ^ n) := by
  refine Polynomial.induction_on (motive := fun Q => ShiftKilled a
    (fun n => Q.eval (n : K) * a ^ n)) P ?_ ?_ ?_
  · intro c
    refine ⟨1, ?_⟩
    funext n
    simp only [Function.iterate_one, shiftDiff, Polynomial.eval_C, Pi.zero_apply, pow_succ]
    ring
  · intro p q hp hq
    simp only [Polynomial.eval_add, add_mul]
    exact hp.add hq
  · intro d c h
    rw [pow_succ, ← mul_assoc]
    simp only [Polynomial.eval_mul_X]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h.index_mul

end Q474.Arithmetic
