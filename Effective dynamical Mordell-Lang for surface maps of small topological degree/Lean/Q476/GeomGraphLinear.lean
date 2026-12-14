import Mathlib
import Q476.GeomGraphHilbert
import Q476.GeomFreeCurve
import Q476.GeomLinearCells

/-!
# Q476. Linear Hilbert functions of evaluated curve coordinates

For a coordinate algebra embedded in a field of transcendence degree one,
the three degree markers leave at most four free exponents. To treat pairs,
we give the third factor a single coordinate equal to one. Its degree can
then be chosen above the threshold without changing the evaluation space.
-/

namespace Q476.GeomGraphLinear

open GeomMonomials GeomGraphHilbert GeomLinearCells GeomCells

variable {K E X J : Type*} [Field K] [Field E] [Algebra K E] [Fintype J]

section Triple

variable {D : Fin 2 → Type*} [∀ i, Fintype (D i)]

theorem integral_formula (x : X → ∀ i, D i → K) (y : X → J → K)
    (m : MonomialOrder (Sigma D ⊕ J)) (B : Subalgebra K (X → K))
    (a : Sigma D ⊕ J → B)
    (ha : ∀ i, (a i : X → K) = fun z => GeomLocal.coordinates (x z) (y z) i)
    (η : B →ₐ[K] E) (hη : Function.Injective η)
    (hE : Algebra.trdeg K E = 1) :
    IntegralFormula (hilbert x y) := by
  classical
  obtain ⟨A, hA, card⟩ := GeomCellPivot.finite_forbidden_card K m
    (degree D J) (vector x y) (vector_add x y) (block D J) (fun _ => rfl)
  have hv : ∀ d : (Sigma D ⊕ J) →₀ ℕ, vector x y d =
      d.prod fun i n => (a i : X → K) ^ n := by
    intro d
    simp only [actual_product, ha]
  have hfield : ∀ d : (Sigma D ⊕ J) →₀ ℕ,
      GeomPivotBasis.standard K m.toSyn (degree D J)
        (fun v => v.prod fun i n => η (a i) ^ n) d ↔ Standard A d := by
    intro d
    exact (GeomEvalTransfer.standard_of_eval_iff K B a η hη m.toSyn
      (degree D J) (vector x y) hv d).symm.trans (hA d)
  have heq : hilbert x y =
      (fun n => Nat.card {u : (Sigma D ⊕ J) → ℕ //
        Standard A u ∧ ∀ i, GeomBlocks.degree (block D J) u i = n i}) :=
    funext fun n => (hilbert_eq_card x y m n).trans (card n)
  rw [heq]
  refine integral_of_standard_cells (block D J) A (cap A) (le_cap A) ?_
  intro c _
  exact GeomFreeCurve.free_card_le_four_of_block_degree hE m (block D J)
    (fun i => η (a i)) (degree D J) (fun _ => rfl) A hfield (cap A) (le_cap A) c

theorem eventually_linear (x : X → ∀ i, D i → K) (y : X → J → K)
    (m : MonomialOrder (Sigma D ⊕ J)) (B : Subalgebra K (X → K))
    (a : Sigma D ⊕ J → B)
    (ha : ∀ i, (a i : X → K) = fun z => GeomLocal.coordinates (x z) (y z) i)
    (η : B →ₐ[K] E) (hη : Function.Injective η)
    (hE : Algebra.trdeg K E = 1) :
    EventuallyLinear (hilbert x y) :=
  (integral_formula x y m B a ha η hη hE).toReal

end Triple

/-- A monomial in a multigraded component is determined by the separate
arrays of its exponents in the blocks. -/
theorem values_span {I : Type*} [Fintype I] {D : I → Type*} [∀ i, Fintype (D i)]
    (x : X → ∀ i, D i → K) (y : X → J → K) (d : I → ℕ) (q : ℕ) :
    GeomGraded.values x y d q = Submodule.span K
      {f : X → K | ∃ (a : ∀ i, D i → ℕ) (b : J → ℕ),
        (∀ i, (∑ j, a i j) = d i) ∧ (∑ j, b j) = q ∧
        f = fun z => (∏ i, ∏ j, x z i j ^ a i j) * ∏ j, y z j ^ b j} := by
  classical
  have heval (e : (Sigma D ⊕ J) →₀ ℕ) :
      GeomGraded.evaluation x y (MvPolynomial.monomial e 1) =
        fun z => (∏ i, ∏ j, x z i j ^ e (Sum.inl ⟨i, j⟩)) *
          ∏ j, y z j ^ e (Sum.inr j) := by
    funext z
    change MvPolynomial.eval (GeomLocal.coordinates (x z) (y z))
      (MvPolynomial.monomial e 1) = _
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_pow, Fintype.prod_sum_type,
      Fintype.prod_sigma] <;> rfl
  rw [GeomGraded.values, GeomGraded.polynomials, MvPolynomial.restrictSupport_eq_span,
    Submodule.map_span, Set.image_image]
  apply congrArg (Submodule.span K)
  ext f
  constructor
  · rintro ⟨e, ⟨ha, hb⟩, rfl⟩
    exact ⟨fun i j => e (Sum.inl ⟨i, j⟩), fun j => e (Sum.inr j), ha, hb, heval e⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    let e : (Sigma D ⊕ J) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Sum.elim (fun u => a u.1 u.2) b)
    exact ⟨e, ⟨ha, hb⟩, heval e⟩

section Pair

universe u

/-- Index types of the two outer factors. The second of these is a point. -/
def PadIndex (A : Type u) : Fin 2 → Type u :=
  Fin.cases (motive := fun _ : Fin 2 => Type u) A (fun _ => PUnit.{u+1})

variable {A : Type u}

def pad {R : Type*} (x : Fin 1 → A → R) (r : R) : ∀ i, PadIndex A i → R :=
  Fin.cases (motive := fun i => PadIndex A i → R) (x 0) (fun _ _ => r)

variable [Fintype A]

instance padIndexFintype (i : Fin 2) : Fintype (PadIndex A i) :=
  Fin.cases (motive := fun j => Fintype (PadIndex A j)) (inferInstanceAs (Fintype A))
    (fun _ => inferInstanceAs (Fintype PUnit.{u+1})) i

private theorem pad_product (x : Fin 1 → A → K) (a : ∀ i, PadIndex A i → ℕ) :
    (∏ i, ∏ j, pad x 1 i j ^ a i j) = ∏ j : A, x 0 j ^ a 0 j := by
  rw [Fin.prod_univ_two]
  have h : (∏ j, pad x 1 1 j ^ a 1 j) = 1 :=
    Finset.prod_eq_one fun j _ => one_pow (a 1 j)
  rw [h, mul_one] <;> rfl

variable (x : X → Fin 1 → A → K) (y : X → J → K)

/-- Padding gives equality of subspaces of functions even in degree zero. -/
theorem values_pad (p q t : ℕ) :
    GeomGraded.values (D := PadIndex A) (fun z => pad (x z) 1) y ![p, t] q =
    GeomGraded.values (D := fun _ : Fin 1 => A) x y ![p] q := by
  rw [values_span, values_span]
  apply congrArg (Submodule.span K)
  ext f
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨fun _ => a 0, b, ?_, hb, ?_⟩
    · intro i
      fin_cases i
      exact ha 0
    · funext z
      simp only [pad_product, Fin.prod_univ_one]
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨pad a t, b, ?_, hb, ?_⟩
    · intro i
      fin_cases i
      · exact ha 0
      · change (∑ _j : PUnit.{u+1}, t) = t
        simp
    · funext z
      simp only [pad_product, Fin.prod_univ_one] <;> rfl

/-- No choice of a sufficiently large third degree changes this dimension. -/
theorem hilbert_pad (p q t : ℕ) :
    hilbert (D := PadIndex A) (fun z => pad (x z) 1) y ![p, q, t] =
      Module.finrank K (GeomGraded.values (D := fun _ : Fin 1 => A) x y ![p] q) :=
  congrArg (fun W : Submodule K (X → K) => Module.finrank K W) (values_pad x y p q t)

variable (m : MonomialOrder (Sigma (PadIndex A) ⊕ J)) (B : Subalgebra K (X → K))
    (hx : ∀ i, (fun z => x z 0 i) ∈ B) (hy : ∀ j, (fun z => y z j) ∈ B)
    (η : B →ₐ[K] E) (hη : Function.Injective η) (hE : Algebra.trdeg K E = 1)

include m hx hy hη hE

/-- An integer-valued affine formula in two degrees with natural slopes. -/
theorem pair_integral :
    ∃ a b c d N : ℕ, ∀ p q : ℕ, N ≤ p → N ≤ q →
      Module.finrank K (GeomGraded.values (D := fun _ : Fin 1 => A) x y ![p] q) + c =
        a * p + b * q + d := by
  have hmem (i : Sigma (PadIndex A) ⊕ J) :
      (fun z => GeomLocal.coordinates (pad (x z) 1) (y z) i) ∈ B := by
    rcases i with ⟨i, j⟩ | j
    · fin_cases i
      · exact hx j
      · exact B.one_mem
    · exact hy j
  let coord : Sigma (PadIndex A) ⊕ J → B := fun i => ⟨_, hmem i⟩
  obtain ⟨a, b, c, d, e, N, hN⟩ := integral_formula
    (D := PadIndex A) (fun z => pad (x z) 1) y m B coord (fun _ => rfl) η hη hE
  refine ⟨a, b, d, c * N + e, N, ?_⟩
  intro p q hp hq
  have hn : ∀ i : Fin 3, N ≤ (![p, q, N] : Fin 3 → ℕ) i := by
    intro i
    fin_cases i
    · exact hp
    · exact hq
    · exact le_rfl
  have h := hN ![p, q, N] hn
  rw [hilbert_pad] at h
  rw [← add_assoc (a * p + b * q)]
  exact h

/-- The same formula in the real form used by the height comparison. -/
theorem pair_linear :
    ∃ (a b : ℕ) (c : ℝ) (N : ℕ), ∀ p q : ℕ, N ≤ p → N ≤ q →
      (Module.finrank K (GeomGraded.values (D := fun _ : Fin 1 => A) x y ![p] q) : ℝ) =
        (a : ℝ) * p + (b : ℝ) * q + c := by
  obtain ⟨a, b, c, d, N, hN⟩ := pair_integral x y m B hx hy η hη hE
  refine ⟨a, b, (d : ℝ) - c, N, ?_⟩
  intro p q hp hq
  have eq := congrArg (fun k : ℕ => (k : ℝ)) (hN p q hp hq)
  push_cast at eq
  rw [← add_sub_assoc]
  exact eq_sub_iff_add_eq.mpr eq

/-- The two degrees used in the simultaneous lift have the same threshold
and the same intercept. The slopes are independent of the choice of ray. -/
theorem pair_rays :
    ∃ (a b : ℕ) (c : ℝ) (N : ℕ), ∀ L e : ℕ, 0 < L → ∀ r : ℕ, N ≤ r →
      (Module.finrank K (GeomGraded.values (D := fun _ : Fin 1 => A) x y
        (fun i => r * ![L] i) r) : ℝ) = ((L : ℝ) * a + b) * r + c ∧
      (Module.finrank K (GeomGraded.values (D := fun _ : Fin 1 => A) x y
        (fun i => r * ![L] i) (r + r * (e + 1))) : ℝ) =
        ((L : ℝ) * a + ((e : ℝ) + 2) * b) * r + c := by
  obtain ⟨a, b, c, N, hN⟩ := pair_linear x y m B hx hy η hη hE
  refine ⟨a, b, c, N, ?_⟩
  intro L e hL r hr
  have hp : N ≤ r * L := hr.trans (Nat.le_mul_of_pos_right r hL)
  have hq : N ≤ r + r * (e + 1) := hr.trans (Nat.le_add_right _ _)
  have hdeg : (fun i : Fin 1 => r * ![L] i) = ![r * L] := by
    funext i
    fin_cases i
    rfl
  rw [hdeg, hN _ _ hp hr, hN _ _ hp hq]
  push_cast
  constructor <;> ring

end Pair

end Q476.GeomGraphLinear
