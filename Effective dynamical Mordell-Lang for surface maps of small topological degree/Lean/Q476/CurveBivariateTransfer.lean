import Q476.CurveBivariate

/-!
# Specialization of the two-variable certificate

Each coefficient table uses finitely many field operations. On the common
cofinite set of validity their evaluations agree with the table read at
the two returned coordinates. The generic denominator stays nonzero there
after deleting its finite zero set.
-/

namespace Q476.CurveBivariate

open Q476.Algo Q476.CurveGenericValues Q476.CurveTail Filter

variable {L F X : Type*} [Field L] [Field F] [Algebra L F] {D N : ℕ}

private theorem value_pow (E : Evaluation L F X) (x : F) (n : ℕ) :
    ∀ᶠ P in cofinite, E.value (x ^ n) P = E.value x P ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using E.eventually_one
  | succ n ih =>
    filter_upwards [ih, E.mul (x ^ n) x] with P h mul
    rw [pow_succ, pow_succ, mul, h]

private theorem value_sum {I : Type*} (E : Evaluation L F X) (s : Finset I)
    (v : I → F) (w : X → I → L)
    (agree : ∀ i, ∀ᶠ P in cofinite, E.value (v i) P = w P i) :
    ∀ᶠ P in cofinite, E.value (∑ i ∈ s, v i) P = ∑ i ∈ s, w P i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using E.eventually_zero
  | @insert i s hi ih =>
    filter_upwards [ih, agree i, E.add (v i) (∑ j ∈ s, v j)] with P h a add
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add, a, h]

theorem value_table (E : Evaluation L F X) (p : Table L D N) (x y : F) :
    ∀ᶠ P in cofinite,
      E.value (∑ jt, p jt • (x ^ jt.1.val * y ^ jt.2.val)) P =
        eval p (E.value x P) (E.value y P) := by
  refine value_sum E Finset.univ (fun jt => p jt • (x ^ jt.1.val * y ^ jt.2.val))
    (fun P jt => p jt * (E.value x P ^ jt.1.val * E.value y P ^ jt.2.val)) ?_
  intro jt
  filter_upwards [E.const (p jt), E.mul (algebraMap L F (p jt)) (x ^ jt.1.val * y ^ jt.2.val),
    E.mul (x ^ jt.1.val) (y ^ jt.2.val), value_pow E x jt.1.val,
    value_pow E y jt.2.val] with P c outer inner hx hy
  rw [Algebra.smul_def, outer, c, inner, hx, hy]

private theorem valid_at_values (E : Evaluation L F X) (x y : F) (p q : Table L D N)
    (den : (∑ jt, q jt • (x ^ jt.1.val * y ^ jt.2.val)) ≠ 0)
    (ratio : x ^ (4*N) * (∑ jt, q jt • (x ^ jt.1.val * y ^ jt.2.val)) =
      ∑ jt, p jt • (x ^ jt.1.val * y ^ jt.2.val)) :
    ∀ᶠ P in cofinite, Valid p q (E.value x P) (E.value y P) := by
  filter_upwards [E.eventually_ne_zero den, value_table E p x y, value_table E q x y,
    value_pow E x (4*N), E.mul (x ^ (4*N)) (∑ jt, q jt • (x ^ jt.1.val * y ^ jt.2.val))]
      with P nonzero numerator denominator power product
  unfold Valid
  rw [← denominator, ← numerator, ← power, ← product, ratio]
  exact ⟨nonzero, rfl⟩

variable [DecidableEq L] {d : ℕ} {C H : DNF (Fin d) L}
  {charts : List (Fin d → PolyExpr (Fin d) L)}
  {j r : ℕ} {surface : Set (NormalPoint L d)}

theorem transfer_iterate (g : ReturnGeometry C H charts j r surface)
    (E : Evaluation L F (Points C)) (σ : F →ₐ[L] F)
    (pull : ∀ t, ∀ᶠ P in cofinite, E.value t (returned g P) = E.value (σ t) P)
    (i : Fin d) (x : F)
    (coords : ∀ᶠ P : Points C in cofinite, P.val.val i = E.value x P)
    (k : ℕ) (p q : Table L D N)
    (den : (∑ jt, q jt • (x ^ jt.1.val * ((σ ^ k) x) ^ jt.2.val)) ≠ 0)
    (ratio : x ^ (4*N) * (∑ jt, q jt • (x ^ jt.1.val * ((σ ^ k) x) ^ jt.2.val)) =
      ∑ jt, p jt • (x ^ jt.1.val * ((σ ^ k) x) ^ jt.2.val)) :
    ∀ᶠ P : Points C in cofinite, Valid p q (P.val.val i)
      (((returned g)^[k] P).val.val i) := by
  have tends : Tendsto (returned g) cofinite cofinite :=
    Tendsto.cofinite_of_finite_preimage_singleton (returned_fibers g)
  have image (n : ℕ) : ∀ᶠ P : Points C in cofinite,
      ((returned g)^[n] P).val.val i = E.value ((σ ^ n) x) P := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact coords
    | succ n ih =>
      filter_upwards [tends.eventually ih, pull ((σ ^ n) x)] with P evalNext next
      rw [Function.iterate_succ_apply, pow_succ']
      exact evalNext.trans next
  filter_upwards [coords, image k, valid_at_values E x ((σ ^ k) x) p q den ratio]
    with P start finish valid
  rw [start, finish]
  exact valid

/-- Three returns suffice for the pole-degree gap used by this certificate. -/
theorem transfer (g : ReturnGeometry C H charts j r surface)
    (E : Evaluation L F (Points C)) (σ : F →ₐ[L] F)
    (pull : ∀ t, ∀ᶠ P in cofinite, E.value t (returned g P) = E.value (σ t) P)
    (i : Fin d) (x : F)
    (coords : ∀ᶠ P : Points C in cofinite, P.val.val i = E.value x P)
    (p q : Table L D N)
    (den : (∑ jt, q jt • (x ^ jt.1.val * ((σ ^ 3) x) ^ jt.2.val)) ≠ 0)
    (ratio : x ^ (4*N) * (∑ jt, q jt • (x ^ jt.1.val * ((σ ^ 3) x) ^ jt.2.val)) =
      ∑ jt, p jt • (x ^ jt.1.val * ((σ ^ 3) x) ^ jt.2.val)) :
    ∀ᶠ P : Points C in cofinite, Valid p q (P.val.val i)
      (((returned g)^[3] P).val.val i) :=
  transfer_iterate g E σ pull i x coords 3 p q den ratio

end Q476.CurveBivariate
