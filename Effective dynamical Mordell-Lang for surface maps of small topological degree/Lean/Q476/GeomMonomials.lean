import Mathlib
import Q476.GeomGraded
import Q476.GeomPivotBasis
import Q476.GeomBlocks

/-!
# Q476. Standard monomials of the actual graded evaluation spaces

The two positive blocks are the first and third coordinates of the
threefold graph. The distinguished block occupies the second coordinate.
-/

namespace Q476.GeomMonomials

variable (D : Fin 2 → Type*) (J : Type*)

/-- Coordinate labels in the order of the three projections. -/
def block : Sigma D ⊕ J → Fin 3 :=
  Sum.elim (fun z => if z.1 = 0 then 0 else 2) (fun _ => 1)

variable [∀ i, Fintype (D i)] [Fintype J]

/-- The block-degree operation as an additive map on monomial exponents. -/
noncomputable def degree : ((Sigma D ⊕ J) →₀ ℕ) →+ (Fin 3 → ℕ) where
  toFun a := GeomBlocks.degree (block D J) (fun t => a t)
  map_zero' := by
    funext j
    simp [GeomBlocks.degree]
  map_add' a b := by
    funext j
    simp only [GeomBlocks.degree, Finsupp.add_apply, Finset.sum_add_distrib, Pi.add_apply]

variable {D J}

theorem degree_apply (a : (Sigma D ⊕ J) →₀ ℕ) (j : Fin 3) :
    degree D J a j = ∑ t, if block D J t = j then a t else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (p := fun t => block D J t = j)
    (Finset.univ.filter fun t => block D J t = j) (by simp) (fun t => a t)).symm

theorem degree_blocks (a : (Sigma D ⊕ J) →₀ ℕ) :
    degree D J a = ![∑ k, a (Sum.inl ⟨0, k⟩), ∑ j, a (Sum.inr j),
      ∑ k, a (Sum.inl ⟨1, k⟩)] := by
  funext j
  rw [degree_apply, Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two]
  fin_cases j <;> norm_num [block]

theorem degree_eq_iff (a : (Sigma D ⊕ J) →₀ ℕ) (d : Fin 2 → ℕ) (m : ℕ) :
    degree D J a = ![d 0, m, d 1] ↔
      (∀ i, (∑ k, a (Sum.inl ⟨i, k⟩)) = d i) ∧ (∑ j, a (Sum.inr j)) = m := by
  rw [degree_blocks]
  constructor
  · intro h
    refine ⟨?_, congrFun h 1⟩
    intro i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 2
  · rintro ⟨hx, hy⟩
    rw [hx 0, hx 1, hy]

variable {K X : Type*} [Field K] (x : X → ∀ i, D i → K) (y : X → J → K)

/-- Evaluate a monomial of coefficient one on all points at once. -/
noncomputable def vector (a : (Sigma D ⊕ J) →₀ ℕ) : X → K :=
  GeomGraded.evaluation x y (MvPolynomial.monomial a 1)

/-- The evaluated monomial is the product in the ring of functions on X. -/
theorem actual_product (a : (Sigma D ⊕ J) →₀ ℕ) :
    vector x y a =
      a.prod (fun i n => (fun z => GeomLocal.coordinates (x z) (y z) i) ^ n) := by
  funext z
  change MvPolynomial.eval (GeomLocal.coordinates (x z) (y z))
      (MvPolynomial.monomial a 1) = _
  simp only [MvPolynomial.eval_monomial, one_mul, Finsupp.prod, Finset.prod_apply, Pi.pow_apply]

theorem vector_add (a b : (Sigma D ⊕ J) →₀ ℕ) :
    vector x y (a + b) = vector x y a * vector x y b := by
  funext z
  change MvPolynomial.eval (GeomLocal.coordinates (x z) (y z))
      (MvPolynomial.monomial (a + b) 1) =
    MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) (MvPolynomial.monomial a 1) *
    MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) (MvPolynomial.monomial b 1)
  rw [← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]

theorem values_eq_piece (d : Fin 2 → ℕ) (m : ℕ) :
    GeomGraded.values x y d m =
      GeomPivotBasis.piece K (degree D J) (vector x y) ![d 0, m, d 1] := by
  have hs : {a : (Sigma D ⊕ J) →₀ ℕ |
      (∀ i, (∑ k, a (Sum.inl ⟨i, k⟩)) = d i) ∧ (∑ j, a (Sum.inr j)) = m} =
      {a | degree D J a = ![d 0, m, d 1]} := Set.ext fun a => (degree_eq_iff a d m).symm
  rw [GeomGraded.values, GeomGraded.polynomials, MvPolynomial.restrictSupport_eq_span,
    Submodule.map_span, Set.image_image, hs] <;> rfl

theorem finrank_values (d : Fin 2 → ℕ) (m : ℕ) {T : Type*}
    [LinearOrder T] [WellFoundedLT T] (key : ((Sigma D ⊕ J) →₀ ℕ) → T)
    (hkey : Function.Injective key) :
    Module.finrank K (GeomGraded.values x y d m) =
      Nat.card {a // degree D J a = ![d 0, m, d 1] ∧
        GeomPivotBasis.standard K key (degree D J) (vector x y) a} := by
  rw [values_eq_piece]
  exact GeomPivotBasis.finrank_piece K key (degree D J) (vector x y) _ hkey

end Q476.GeomMonomials
