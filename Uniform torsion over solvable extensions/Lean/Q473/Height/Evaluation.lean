import Mathlib

/-!
# Specializing a fixed finite system of rational functions

The four hypotheses match the constant target case of
`ArithmeticJacobian.IsEval` in OAI's `HeightCriterion.lean` at commit
`0a7d702ba75db81ba09de7600adeefcd637588c1`.
The index set on which a relation holds can depend on the elements of the field.
-/

open Filter

namespace Q473.Height

variable {ι F k : Type*} [Field F] [Field k]

/-- Evaluation preserves each fixed ring relation eventually. -/
structure IsEval (l : Filter ι) (eval : F → ι → k) : Prop where
  zero : ∀ᶠ i in l, eval 0 i = 0
  one : ∀ᶠ i in l, eval 1 i = 1
  add (x y : F) : ∀ᶠ i in l, eval (x + y) i = eval x i + eval y i
  mul (x y : F) : ∀ᶠ i in l, eval (x * y) i = eval x i * eval y i

namespace IsEval

variable {l : Filter ι} {eval : F → ι → k}

theorem filter_mono (h : IsEval l eval) {l' : Filter ι} (hl : l' ≤ l) :
    IsEval l' eval where
  zero := h.zero.filter_mono hl
  one := h.one.filter_mono hl
  add x y := (h.add x y).filter_mono hl
  mul x y := (h.mul x y).filter_mono hl

theorem of_cofinite {ev : F → ℕ → k} (h : IsEval cofinite ev)
    {L : Filter ℕ} (hL : L ≤ atTop) : IsEval L ev :=
  h.filter_mono (hL.trans atTop_le_cofinite)

/-- The canonical choice of an ultrafilter extending the tails of the sequence. -/
theorem to_ultrafilter {ev : F → ℕ → k} (h : IsEval cofinite ev) :
    IsEval (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) ev :=
  h.of_cofinite (Ultrafilter.of_le _)

theorem nonzero_and_inv (h : IsEval l eval) {x : F} (hx : x ≠ 0) :
    ∀ᶠ i in l, eval x i ≠ 0 ∧ eval (x⁻¹) i = (eval x i)⁻¹ := by
  filter_upwards [h.mul x x⁻¹, h.one] with i hmul hone
  have hprod : eval x i * eval (x⁻¹) i = 1 := by
    rw [← hmul, mul_inv_cancel₀ hx, hone]
  have hne : eval x i ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hprod
    exact zero_ne_one hprod
  exact ⟨hne, mul_left_cancel₀ hne (hprod.trans (mul_inv_cancel₀ hne).symm)⟩

theorem nonzero (h : IsEval l eval) {x : F} (hx : x ≠ 0) :
    ∀ᶠ i in l, eval x i ≠ 0 :=
  (h.nonzero_and_inv hx).mono fun _ hi => hi.1

theorem inv (h : IsEval l eval) (x : F) :
    ∀ᶠ i in l, eval (x⁻¹) i = (eval x i)⁻¹ := by
  by_cases hx : x = 0
  · subst x
    filter_upwards [h.zero] with i hi
    rw [inv_zero, hi, inv_zero]
  · exact (h.nonzero_and_inv hx).mono fun _ hi => hi.2

theorem div (h : IsEval l eval) (x y : F) :
    ∀ᶠ i in l, eval (x / y) i = eval x i / eval y i := by
  filter_upwards [h.mul x y⁻¹, h.inv y] with i hmul hinv
  rw [div_eq_mul_inv, hmul, hinv, div_eq_mul_inv]

theorem pow (h : IsEval l eval) (x : F) (m : ℕ) :
    ∀ᶠ i in l, eval (x ^ m) i = eval x i ^ m := by
  induction m with
  | zero => simpa only [pow_zero] using h.one
  | succ m ih =>
    filter_upwards [h.mul (x ^ m) x, ih] with i hmul hp
    rw [pow_succ, hmul, hp, pow_succ]

theorem finite_nonzero {A : Type*} [Finite A] (h : IsEval l eval)
    (f : A → F) (hf : ∀ a, f a ≠ 0) :
    ∀ᶠ i in l, ∀ a, eval (f a) i ≠ 0 :=
  eventually_all.mpr fun a => h.nonzero (hf a)

/-- All denominators in (2) are nonzero on a common set of indices. -/
theorem ratio (h : IsEval l eval) (x : F) {y : F} (hy : y ≠ 0) (m : ℕ) :
    ∀ᶠ i in l, eval y i ^ m ≠ 0 ∧
      eval (x / y ^ m) i = eval x i / eval y i ^ m := by
  filter_upwards [h.nonzero hy, h.div x (y ^ m), h.pow y m] with i hn hd hp
  exact ⟨pow_ne_zero m hn, by rw [hd, hp]⟩

/-- A single index set works for every chart and every coordinate in (2).
The numerator may vanish. The chart can be selected after choosing the index. -/
theorem charts {A I D : Type*} [Finite A] [Finite I] [Finite D]
    (h : IsEval l eval) (f : A → I → F) (hf : ∀ a j, f a j ≠ 0)
    (J : A → F) (hJ : ∀ a, J a ≠ 0) (g : D → F) (m : ℕ) :
    ∀ᶠ i in l, ∀ a, eval (J a) i ≠ 0 ∧
      (∀ j, eval (f a j) i ≠ 0) ∧
      (∀ j, eval (g j / J a ^ m) i = eval (g j) i / eval (J a) i ^ m) := by
  refine eventually_all.mpr fun a => ?_
  refine (h.nonzero (hJ a)).and ((h.finite_nonzero (f a) (hf a)).and ?_)
  refine eventually_all.mpr fun j => ?_
  exact (h.ratio (g j) (hJ a) m).mono fun _ hi => hi.2

end IsEval
end Q473.Height
