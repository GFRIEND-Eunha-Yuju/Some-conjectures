import Q474.Decision.ZeroTest
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Q474.Decision.Rational

def commonDen (l : List Code) : ℕ := l.foldr (fun c d => den c * d) 1
def sizeAt (A : ℕ) (l : List Code) : ℕ :=
  l.foldr (fun c b => (c.1 + c.2.1) + A * b) 0

theorem commonDen_primrec : Primrec commonDen := by
  have hs : Primrec₂ (fun (_ : List Code) (z : Code × ℕ) => den z.1 * z.2) :=
    Primrec₂.mk (Primrec.nat_mul.comp (den_primrec.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldr Primrec.id (Primrec.const 1) hs

theorem sizeAt_primrec : Primrec₂ sizeAt := by
  have hc : Primrec (fun z : (ℕ × List Code) × Code × ℕ => z.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hs : Primrec₂ (fun (u : ℕ × List Code) (z : Code × ℕ) =>
      (z.1.1 + z.1.2.1) + u.1 * z.2) :=
    Primrec₂.mk (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.fst.comp hc) (Primrec.fst.comp (Primrec.snd.comp hc)))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
  exact Primrec₂.mk (Primrec.list_foldr Primrec.snd (Primrec.const 0) hs)

theorem commonDen_pos (l : List Code) : 0 < commonDen l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons c l ih => exact Nat.mul_pos (den_pos c) ih

variable {K : Type*} [Field K] [CharZero K]

private theorem cast_integral (n : ℕ) : IsIntegral ℤ (n : K) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := (n : ℤ)))

theorem eval_integral {a : K} (ha : IsIntegral ℤ a) (l : List Code) :
    IsIntegral ℤ ((commonDen l : K) * eval a l) := by
  induction l with
  | nil => simpa using (cast_integral (K := K) 0)
  | cons c l ih =>
    have hc : (decode c : K) * (den c : K) = (c.1 : K) - (c.2.1 : K) := by
      have hn : (den c : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (den_pos c))
      rw [decode, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast,
        Rat.cast_natCast, div_mul_cancel₀ _ hn]
    have h := (((cast_integral (K := K) c.1).sub (cast_integral c.2.1)).mul
      (cast_integral (commonDen l))).add (((cast_integral (den c)).mul ha).mul ih)
    rw [← hc] at h
    change IsIntegral ℤ (((den c * commonDen l : ℕ) : K) * eval a (c :: l))
    rw [Nat.cast_mul, eval_cons]
    convert h using 1
    ring

private theorem norm_digit (c : Code) :
    ‖(decode c : ℂ)‖ ≤ ((c.1 + c.2.1 : ℕ) : ℝ) := by
  have h : (1 : ℝ) ≤ den c := by exact_mod_cast den_pos c
  rw [decode, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast,
    Rat.cast_natCast, norm_div, Complex.norm_natCast, Nat.cast_add]
  exact (div_le_self (norm_nonneg _) h).trans
    (by simpa using norm_sub_le (c.1 : ℂ) (c.2.1 : ℂ))

theorem eval_norm (a : ℂ) {A : ℕ} (ha : ‖a‖ ≤ A) (l : List Code) :
    ‖eval a l‖ ≤ (sizeAt A l : ℝ) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    change ‖eval a (c :: l)‖ ≤ ((c.1 + c.2.1 + A * sizeAt A l : ℕ) : ℝ)
    rw [eval_cons, Nat.cast_add, Nat.cast_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (norm_digit c) (mul_le_mul ha ih (norm_nonneg _) (by positivity))

theorem eval_map (σ : K →+* ℂ) (a : K) (l : List Code) :
    σ (eval a l) = eval (σ a) l := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ih]

private theorem eval_large (a : ℂ) (ha : 1 ≤ ‖a‖) (l : List Code) :
    ‖a‖ * ‖eval a l‖ ≤ (sizeAt 1 l : ℝ) * ‖a‖ ^ l.length := by
  induction l with
  | nil => simp [sizeAt]
  | cons c l ih =>
    have h := (norm_digit c).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha (n := l.length)))
    change ‖a‖ * ‖eval a (c :: l)‖ ≤
      ((c.1 + c.2.1 + 1 * sizeAt 1 l : ℕ) : ℝ) * ‖a‖ ^ (l.length + 1)
    rw [eval_cons, Nat.cast_add, one_mul, pow_succ]
    have hb := norm_add_le (decode c : ℂ) (a * eval a l)
    rw [norm_mul] at hb
    have hs := mul_le_mul_of_nonneg_left (hb.trans (add_le_add h ih)) (norm_nonneg a)
    exact hs.trans (le_of_eq (by ring))

theorem root_norm {a : K} {rel : List Code} (hr : Relation a rel)
    (σ : K →+* ℂ) : ‖σ a‖ ≤ ((sizeAt 1 rel + 1 : ℕ) : ℝ) := by
  by_cases h : 1 ≤ ‖σ a‖
  · have he := congrArg σ hr.2
    rw [map_pow, eval_map] at he
    have hb := eval_large (σ a) h rel
    rw [← he, norm_pow] at hb
    have hu := le_of_mul_le_mul_right hb (pow_pos (lt_of_lt_of_le zero_lt_one h) _)
    rw [Nat.cast_add, Nat.cast_one]
    exact hu.trans (le_add_of_nonneg_right zero_le_one)
  · rw [Nat.cast_add, Nat.cast_one]
    exact (le_of_not_ge h).trans (le_add_of_nonneg_left (by positivity))

end Q474.Decision.Rational
