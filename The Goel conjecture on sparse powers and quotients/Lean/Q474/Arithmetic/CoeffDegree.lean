import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Finset.Lattice.Fold

/-!
§6. Degree in the polynomial parameter in a group algebra. A unique product
among the highest-degree coefficients prevents cancellation in convolution.
-/

namespace Q474.Arithmetic
open scoped BigOperators

variable {K Γ : Type*} [Field K]

/-- The largest polynomial degree among the nonzero coefficients, or zero
for the zero group-algebra element. -/
noncomputable def coefficientNatDegree (F : MonoidAlgebra (Polynomial K) Γ) : ℕ :=
  F.coeff.support.sup fun γ => (F.coeff γ).natDegree

@[simp] theorem coefficientNatDegree_zero :
    coefficientNatDegree (0 : MonoidAlgebra (Polynomial K) Γ) = 0 := by
  simp [coefficientNatDegree]

theorem coeff_natDegree_le (F : MonoidAlgebra (Polynomial K) Γ) (γ : Γ) :
    (F.coeff γ).natDegree ≤ coefficientNatDegree F := by
  by_cases h : F.coeff γ = 0
  · rw [h, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  exact Finset.le_sup (f := fun x => (F.coeff x).natDegree)
    (Finsupp.mem_support_iff.mpr h)

theorem coefficientNatDegree_le_iff (F : MonoidAlgebra (Polynomial K) Γ) (d : ℕ) :
    coefficientNatDegree F ≤ d ↔ ∀ γ, (F.coeff γ).natDegree ≤ d := by
  constructor
  · exact fun h γ => (coeff_natDegree_le F γ).trans h
  · intro h
    exact Finset.sup_le_iff.mpr fun γ _ => h γ

theorem coefficientNatDegree_single (γ : Γ) (Q : Polynomial K) :
    coefficientNatDegree (MonoidAlgebra.single γ Q) = Q.natDegree := by
  classical
  apply le_antisymm
  · apply (coefficientNatDegree_le_iff _ _).mpr
    intro x
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split
    · exact le_rfl
    · rw [Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · simpa only [MonoidAlgebra.coeff_single, Finsupp.single_eq_same] using
      (coeff_natDegree_le (MonoidAlgebra.single γ Q) γ)

private theorem top_degree_nonempty {F : MonoidAlgebra (Polynomial K) Γ} (hF : F ≠ 0) :
    (F.coeff.support.filter fun x => (F.coeff x).natDegree = coefficientNatDegree F).Nonempty := by
  have hs : F.coeff.support.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    exact hF (MonoidAlgebra.coeff_eq_zero.mp (Finsupp.support_eq_empty.mp h))
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup F.coeff.support hs
    (fun x => (F.coeff x).natDegree)
  exact ⟨x, Finset.mem_filter.mpr ⟨hx, he.symm⟩⟩

variable [CommGroup Γ]

private theorem coeff_convolution [DecidableEq Γ]
    (F G : MonoidAlgebra (Polynomial K) Γ) (γ : Γ) :
    (F * G).coeff γ =
      ∑ p ∈ (F.coeff.support ×ˢ G.coeff.support).filter (fun p => p.1 * p.2 = γ),
        F.coeff p.1 * G.coeff p.2 := by
  rw [Finset.sum_filter, Finset.sum_product]
  exact MonoidAlgebra.coeff_mul F G γ

theorem coefficientNatDegree_mul_le (F G : MonoidAlgebra (Polynomial K) Γ) :
    coefficientNatDegree (F * G) ≤ coefficientNatDegree F + coefficientNatDegree G := by
  classical
  apply (coefficientNatDegree_le_iff _ _).mpr
  intro γ
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_convolution, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun p _ => Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  exact lt_of_le_of_lt
    (Polynomial.natDegree_mul_le_of_le (coeff_natDegree_le F p.1) (coeff_natDegree_le G p.2)) hn

variable [UniqueProds Γ]

/-- Ordered root groups have unique products. Only this property is needed
to find one pair of highest-degree coefficients whose product survives. -/
theorem coefficientNatDegree_mul {F G : MonoidAlgebra (Polynomial K) Γ}
    (hF : F ≠ 0) (hG : G ≠ 0) :
    coefficientNatDegree (F * G) = coefficientNatDegree F + coefficientNatDegree G := by
  classical
  apply le_antisymm (coefficientNatDegree_mul_le F G)
  obtain ⟨x, hx, y, hy, hu⟩ := UniqueProds.uniqueMul_of_nonempty
    (top_degree_nonempty hF) (top_degree_nonempty hG)
  obtain ⟨hxs, hxd⟩ := Finset.mem_filter.mp hx
  obtain ⟨hys, hyd⟩ := Finset.mem_filter.mp hy
  apply le_trans _ (coeff_natDegree_le (F * G) (x * y))
  apply Polynomial.le_natDegree_of_ne_zero
  have hmem : (x, y) ∈ (F.coeff.support ×ˢ G.coeff.support).filter
      (fun p => p.1 * p.2 = x * y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxs, hys⟩, rfl⟩
  rw [coeff_convolution, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single_of_mem (x, y) hmem]
  · change (F.coeff x * G.coeff y).coeff (coefficientNatDegree F + coefficientNatDegree G) ≠ 0
    rw [← hxd, ← hyd, Polynomial.coeff_mul_degree_add_degree]
    exact mul_ne_zero
      (Polynomial.leadingCoeff_ne_zero.mpr (Finsupp.mem_support_iff.mp hxs))
      (Polynomial.leadingCoeff_ne_zero.mpr (Finsupp.mem_support_iff.mp hys))
  · intro p hp hne
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hs₁, hs₂⟩ := Finset.mem_product.mp hs
    by_contra h
    have ht := (Polynomial.le_natDegree_of_ne_zero h).trans Polynomial.natDegree_mul_le
    have hxle := coeff_natDegree_le F p.1
    have hyle := coeff_natDegree_le G p.2
    have h₁ : (F.coeff p.1).natDegree = coefficientNatDegree F := by omega
    have h₂ : (G.coeff p.2).natDegree = coefficientNatDegree G := by omega
    have hpair := hu (Finset.mem_filter.mpr ⟨hs₁, h₁⟩) (Finset.mem_filter.mpr ⟨hs₂, h₂⟩) he
    exact hne (Prod.ext hpair.1 hpair.2)

/-- A multiplier no larger in degree than the denominator does not increase
the maximal degree of the numerator, even if the quotient is zero. -/
theorem hadamard_multiplier_degree_le {F G H : MonoidAlgebra (Polynomial K) Γ}
    (hG : G ≠ 0) (Q : Polynomial K) (hQ : Q.natDegree ≤ coefficientNatDegree G)
    (h : MonoidAlgebra.single (1 : Γ) Q * F = G * H) :
    coefficientNatDegree H ≤ coefficientNatDegree F := by
  by_cases hH : H = 0
  · rw [hH, coefficientNatDegree_zero]
    exact Nat.zero_le _
  have hdeg := coefficientNatDegree_mul_le (MonoidAlgebra.single (1 : Γ) Q) F
  rw [h, coefficientNatDegree_mul hG hH, coefficientNatDegree_single] at hdeg
  exact Nat.le_of_add_le_add_left (hdeg.trans (Nat.add_le_add_right hQ _))

theorem hadamard_merged_degree_le {F G H : MonoidAlgebra (Polynomial K) Γ}
    (hG : G ≠ 0) (γ : Γ)
    (h : MonoidAlgebra.single (1 : Γ) (G.coeff γ) * F = G * H) :
    coefficientNatDegree H ≤ coefficientNatDegree F :=
  hadamard_multiplier_degree_le hG _ (coeff_natDegree_le G γ) h

end Q474.Arithmetic
