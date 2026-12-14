import Mathlib

/-!
# Executable arithmetic on coefficient lists

The first entry is the constant coefficient. Lists may end in zeroes.
Only the specification uses Mathlib polynomials. The operations act directly
on lists and use only arithmetic and equality tests in the coefficient ring.
-/

namespace Q472.FieldModel.Lists

variable {K : Type*} [CommRing K]

noncomputable def poly : List K → Polynomial K
  | [] => 0
  | a :: l => Polynomial.C a + Polynomial.X * poly l

@[simp] theorem poly_nil : poly ([] : List K) = 0 := rfl

@[simp] theorem poly_cons (a : K) (l : List K) :
    poly (a :: l) = Polynomial.C a + Polynomial.X * poly l := rfl

theorem coeff_poly (l : List K) (i : ℕ) :
    (poly l).coeff i = l[i]?.getD 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero]
    | succ i => simp [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul, ih]

def add : List K → List K → List K
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: add l m

def scale (a : K) (l : List K) : List K := l.map (fun b => a * b)

def sub (l m : List K) : List K := add l (scale (-1) m)

def mul : List K → List K → List K
  | [], _ => []
  | a :: l, m => add (scale a m) (0 :: mul l m)

def eval : List K → K → K
  | [], _ => 0
  | a :: l, x => a + x * eval l x

def allZero [DecidableEq K] : List K → Bool
  | [] => true
  | a :: l => decide (a = 0) && allZero l

def eqb [DecidableEq K] (l m : List K) : Bool := allZero (sub l m)

theorem poly_add (l m : List K) : poly (add l m) = poly l + poly m := by
  induction l generalizing m with
  | nil => simp [add]
  | cons a l ih =>
    cases m with
    | nil => simp [add]
    | cons b m =>
      rw [add, poly_cons, poly_cons, poly_cons, map_add, ih]
      ring

theorem poly_scale (a : K) (l : List K) :
    poly (scale a l) = Polynomial.C a * poly l := by
  induction l with
  | nil => simp [scale]
  | cons b l ih =>
    change poly (a * b :: scale a l) = _
    rw [poly_cons, poly_cons, ih, map_mul]
    ring

theorem poly_sub (l m : List K) : poly (sub l m) = poly l - poly m := by
  simp [sub, poly_add, poly_scale, sub_eq_add_neg]

theorem poly_mul (l m : List K) : poly (mul l m) = poly l * poly m := by
  induction l with
  | nil => simp [mul]
  | cons a l ih =>
    rw [mul, poly_add, poly_scale, poly_cons, poly_cons, ih, map_zero]
    ring

theorem eval_eq (l : List K) (x : K) : eval l x = (poly l).eval x := by
  induction l with
  | nil => simp [eval]
  | cons a l ih => simp [eval, ih, Polynomial.eval_add, Polynomial.eval_mul]

theorem poly_surjective : Function.Surjective (poly (K := K)) := by
  intro p
  induction p using Polynomial.induction_on with
  | C a => exact ⟨[a], by simp⟩
  | add p q hp hq =>
    obtain ⟨l, hl⟩ := hp
    obtain ⟨m, hm⟩ := hq
    exact ⟨add l m, by rw [poly_add, hl, hm]⟩
  | monomial n a ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨0 :: l, ?_⟩
    rw [poly_cons, hl, map_zero, pow_succ]
    ring

theorem allZero_iff [DecidableEq K] (l : List K) :
    allZero l = true ↔ poly l = 0 := by
  induction l with
  | nil => simp [allZero]
  | cons a l ih =>
    rw [allZero, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨ha, hl⟩
      simp [ha, hl]
    · intro h
      constructor
      · have hc := congrArg (fun p : Polynomial K => p.coeff 0) h
        simp only [coeff_poly] at hc
        simpa using hc
      · apply Polynomial.ext
        intro i
        have hc := congrArg (fun p : Polynomial K => p.coeff (i + 1)) h
        simp only [coeff_poly] at hc ⊢
        simpa using hc

theorem eqb_iff [DecidableEq K] (l m : List K) :
    eqb l m = true ↔ poly l = poly m := by
  rw [eqb, allZero_iff, poly_sub, sub_eq_zero]

end Q472.FieldModel.Lists
