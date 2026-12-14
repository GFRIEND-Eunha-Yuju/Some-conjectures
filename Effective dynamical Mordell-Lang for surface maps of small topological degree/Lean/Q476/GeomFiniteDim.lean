import Mathlib
import Q476.GeomGraded

/-!
# Q476. Finite-dimensional spaces of multihomogeneous coordinate functions

Each exponent is bounded by the degree of its own block. A finite box
therefore contains every possible monomial. Restriction to an arbitrary
family of points can only decrease the dimension.
-/

namespace Q476.GeomFiniteDim

open GeomGraded

variable {K σ : Type*} [Field K]

/-- An exponent bound gives an inclusion into the standard bounded space. -/
theorem le_restrictDegree (P : Submodule K (MvPolynomial σ K)) (N : ℕ)
    (h : ∀ p ∈ P, ∀ a ∈ p.support, ∀ i, a i ≤ N) :
    P ≤ MvPolynomial.restrictDegree σ K N := by
  intro p hp
  exact (MvPolynomial.mem_restrictDegree σ p N).mpr (h p hp)

theorem finite_of_bounded [Finite σ] (P : Submodule K (MvPolynomial σ K)) (N : ℕ)
    (h : ∀ p ∈ P, ∀ a ∈ p.support, ∀ i, a i ≤ N) :
    FiniteDimensional K P :=
  FiniteDimensional.of_injective (Submodule.inclusion (le_restrictDegree P N h))
    (Submodule.inclusion_injective (le_restrictDegree P N h))

/-- The box contains at most one monomial for each assignment of an
integer in the interval from zero to N to every coordinate. -/
theorem finrank_of_bounded [Fintype σ] (P : Submodule K (MvPolynomial σ K)) (N : ℕ)
    (h : ∀ p ∈ P, ∀ a ∈ p.support, ∀ i, a i ≤ N) :
    Module.finrank K P ≤ (N + 1) ^ Fintype.card σ := by
  classical
  let box := {a : σ →₀ ℕ | ∀ i, a i ≤ N}
  let encode : ↥box → σ → Fin (N + 1) := fun a i => ⟨a.val i, Nat.lt_succ_of_le (a.prop i)⟩
  have hinj : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    exact congrArg Fin.val (congrFun hab i)
  letI : Finite ↥box := Finite.of_injective encode hinj
  letI : Fintype ↥box := Fintype.ofFinite _
  refine (Submodule.finrank_mono (le_restrictDegree P N h)).trans ?_
  change Module.finrank K (MvPolynomial.restrictSupport K box) ≤ _
  rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K box)]
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective encode hinj

variable {I J X : Type*} {D : I → Type*}
  [Fintype I] [∀ i, Fintype (D i)] [Fintype J]

/-- A coordinate has exponent no larger than the sum for its own block.
The supremum over the empty family is zero. -/
theorem exponent_bound {p : MvPolynomial (Sigma D ⊕ J) K} {d : I → ℕ} {m : ℕ}
    (hp : HasDegrees p d m) (a : (Sigma D ⊕ J) →₀ ℕ) (ha : a ∈ p.support)
    (i : Sigma D ⊕ J) :
    a i ≤ max (Finset.univ.sup d) m := by
  rcases i with ⟨i, j⟩ | j
  · calc
      _ ≤ ∑ k, a (Sum.inl ⟨i, k⟩) :=
        Finset.single_le_sum (f := fun k : D i => a (Sum.inl ⟨i, k⟩))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ = d i := (hp a ha).1 i
      _ ≤ Finset.univ.sup d := Finset.le_sup (f := d) (Finset.mem_univ i)
      _ ≤ _ := le_max_left _ _
  · calc
      _ ≤ ∑ k, a (Sum.inr k) :=
        Finset.single_le_sum (f := fun k : J => a (Sum.inr k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ = m := (hp a ha).2
      _ ≤ _ := le_max_right _ _

instance polynomials_finite (d : I → ℕ) (m : ℕ) :
    Module.Finite K (polynomials K D J d m) :=
  finite_of_bounded (polynomials K D J d m) (max (Finset.univ.sup d) m)
    (fun _ hp => exponent_bound (mem_polynomials_iff.mp hp))

instance values_finite (x : X → ∀ i, D i → K) (y : X → J → K)
    (d : I → ℕ) (m : ℕ) : Module.Finite K (values x y d m) := by
  unfold values
  infer_instance

theorem finrank_values_le (x : X → ∀ i, D i → K) (y : X → J → K)
    (d : I → ℕ) (m : ℕ) :
    Module.finrank K (values x y d m) ≤ Module.finrank K (polynomials K D J d m) :=
  Submodule.finrank_map_le (evaluation x y) (polynomials K D J d m)

theorem finrank_values_bound (x : X → ∀ i, D i → K) (y : X → J → K)
    (d : I → ℕ) (m : ℕ) :
    Module.finrank K (values x y d m) ≤
      (max (Finset.univ.sup d) m + 1) ^ Fintype.card (Sigma D ⊕ J) :=
  (finrank_values_le x y d m).trans
    (finrank_of_bounded (polynomials K D J d m) (max (Finset.univ.sup d) m)
      (fun _ hp => exponent_bound (mem_polynomials_iff.mp hp)))

end Q476.GeomFiniteDim
