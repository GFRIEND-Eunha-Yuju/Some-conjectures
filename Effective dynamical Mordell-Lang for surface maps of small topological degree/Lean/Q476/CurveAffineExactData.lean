import Q476.ClosureMonic
import Q476.CurveFieldDescent

/-! Search for a denominator D and a monic integer equation for D*x.
The equation gives a degree bound and a uniform complex root bound.
The search uses arithmetic and equality in the given algebraic extension. -/

namespace Q476.CurveAffineExact

open Polynomial Q476.Algo.Closure

variable {L : Type*} [Field L]

def evalWord (x : L) (cs : List ℤ) : L :=
  horner x (cs.map (algebraMap ℤ L))

@[simp] theorem evalWord_nil (x : L) : evalWord x [] = 1 := rfl

@[simp] theorem evalWord_cons (x : L) (c : ℤ) (cs : List ℤ) :
    evalWord x (c :: cs) = (c : L) + x * evalWord x cs := rfl

theorem map_evalWord {E : Type*} [Field E] (f : L →+* E) (x : L) (cs : List ℤ) :
    f (evalWord x cs) = evalWord (f x) cs := by
  induction cs with
  | nil => simp
  | cons c cs ih => rw [evalWord_cons, map_add, map_mul, map_intCast, ih, evalWord_cons]

theorem integral_of_word (x : L) (cs : List ℤ) (h : evalWord x cs = 0) :
    IsIntegral ℤ x := by
  obtain ⟨p, monic, _, eval⟩ := exists_horner_polynomial (algebraMap ℤ L) cs
  exact ⟨p, monic, (eval x).trans h⟩

private theorem word_of_monic (x : L) (n : ℕ) (p : ℤ[X]) (hp : p.Monic)
    (hd : p.natDegree = n) : ∃ cs, p.eval₂ (algebraMap ℤ L) x = evalWord x cs := by
  induction n generalizing p with
  | zero =>
    rw [hp.natDegree_eq_zero.mp hd]
    exact ⟨[], by simp⟩
  | succ n ih =>
    have hdiv : p.divX.natDegree = n := by
      simp [natDegree_divX_eq_natDegree_tsub_one, hd]
    have hm : p.divX.Monic := by
      change p.divX.coeff p.divX.natDegree = 1
      rw [hdiv, coeff_divX]
      have h : p.coeff p.natDegree = 1 := hp
      rw [hd] at h
      exact h
    obtain ⟨cs, he⟩ := ih p.divX hm hdiv
    refine ⟨p.coeff 0 :: cs, ?_⟩
    have identity := congrArg (Polynomial.eval₂ (algebraMap ℤ L) x) (X_mul_divX_add p)
    rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, he, add_comm] at identity
    exact identity.symm

def weight (cs : List ℤ) : ℕ := (cs.map Int.natAbs).sum

private theorem large_value (x : ℂ) (cs : List ℤ)
    (large : (weight cs : ℝ) + 1 ≤ ‖x‖) : 1 ≤ ‖evalWord x cs‖ := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have split : weight (c :: cs) = c.natAbs + weight cs := by simp [weight]
    rw [split, Nat.cast_add] at large
    have hc : ‖(c : ℂ)‖ = (c.natAbs : ℝ) := by simp
    have tail := ih (by linarith only [large, Nat.cast_nonneg (α := ℝ) c.natAbs])
    have mul : ‖x‖ ≤ ‖x * evalWord x cs‖ := by
      rw [norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) tail
    have triangle := norm_sub_le (evalWord x (c :: cs)) (c : ℂ)
    rw [evalWord_cons, add_sub_cancel_left, hc] at triangle
    rw [evalWord_cons]
    linarith only [large, mul, triangle, Nat.cast_nonneg (α := ℝ) (weight cs)]

theorem root_bound (x : ℂ) (cs : List ℤ) (h : evalWord x cs = 0) :
    ‖x‖ ≤ ((weight cs + 1 : ℕ) : ℝ) := by
  rw [Nat.cast_add, Nat.cast_one]
  apply le_of_not_gt
  intro gt
  have contra := large_value x cs gt.le
  rw [h, norm_zero] at contra
  exact (not_le_of_gt zero_lt_one) contra

variable [Algebra ℚ L]

theorem degree_le (x : L) (cs : List ℤ) (h : evalWord x cs = 0) :
    (minpoly ℚ x).natDegree ≤ cs.length := by
  obtain ⟨p, monic, degree, eval⟩ :=
    exists_horner_polynomial (algebraMap ℚ L) (cs.map (algebraMap ℤ ℚ))
  have ann : Polynomial.aeval x p = 0 := by
    rw [aeval_def, eval, List.map_map]
    have tower : (algebraMap ℚ L) ∘ (algebraMap ℤ ℚ) = (algebraMap ℤ L : ℤ → L) := by
      funext z
      simp
    rw [tower]
    exact h
  rw [List.length_map] at degree
  exact (natDegree_le_natDegree (minpoly.min ℚ x monic ann)).trans degree.le

variable [Algebra.IsAlgebraic ℚ L]

theorem has_equation (x : L) :
    ∃ p : ℕ × List ℤ, p.1 ≠ 0 ∧ evalWord ((p.1 : L) * x) p.2 = 0 := by
  obtain ⟨E, finite, hx, _⟩ :=
    CurveFieldDescent.exists_descent x x (fun _ : Unit => (none : Option L)) () ∅
  let : NumberField E := CurveFieldDescent.numberField E finite
  obtain ⟨D, hd, z, hz, _⟩ :=
    NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow (⟨x, hx⟩ : E)
  have integral : IsIntegral ℤ ((D : E) * (⟨x, hx⟩ : E)) := by
    rw [hz]
    exact z.isIntegral_coe
  have lifted := map_isIntegral_int E.val integral
  rw [map_mul, map_natCast] at lifted
  change IsIntegral ℤ ((D : L) * x) at lifted
  obtain ⟨p, monic, ann⟩ := lifted
  obtain ⟨cs, eval⟩ := word_of_monic ((D : L) * x) p.natDegree p monic rfl
  exact ⟨(D, cs), hd, eval.symm.trans ann⟩

variable [DecidableEq L]

def equation (x : L) : ℕ × List ℤ := Encodable.choose (has_equation x)

theorem equation_spec (x : L) :
    (equation x).1 ≠ 0 ∧ evalWord (((equation x).1 : L) * x) (equation x).2 = 0 :=
  Encodable.choose_spec (has_equation x)

def bound (x : L) : ℕ := max (equation x).1 (weight (equation x).2 + 1)

theorem lifted_bound {E : Type*} [Field E] (f : E →+* L) (a : E) (x : L)
    (eq : f a = x) (σ : E →+* ℂ) :
    ‖σ (((equation x).1 : E) * a)‖ ≤ (bound x : ℝ) := by
  have root : evalWord (((equation x).1 : E) * a) (equation x).2 = 0 := by
    apply f.injective
    rw [map_evalWord, map_mul, map_natCast, eq, map_zero]
    exact (equation_spec x).2
  refine (root_bound _ (equation x).2 ?_).trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [← map_evalWord, root, map_zero]

theorem nat_bound (n : ℕ) : n ≤ bound (n : L) := by
  let σ : L →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  have h := lifted_bound (RingHom.id L) (n : L) (n : L) rfl σ
  rw [map_mul, map_natCast, map_natCast, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast] at h
  have positive : 1 ≤ ((equation (n : L)).1 : ℝ) := by
    exact_mod_cast (show 1 ≤ (equation (n : L)).1 from Nat.pos_of_ne_zero (equation_spec _).1)
  exact Nat.cast_le.mp ((le_mul_of_one_le_left (Nat.cast_nonneg n) positive).trans h)

end Q476.CurveAffineExact
