import Mathlib

/-!
# Q476. A homogeneous slice of the ideal of a pencil

Once a power of the irrelevant ideal is contained in the sum of a
homogeneous ideal and two linear forms, the two forms generate every
subsequent graded piece modulo that ideal.
-/

namespace Q476.GeomPencilSlice

open MvPolynomial
open scoped Pointwise

variable {σ K : Type*} [Field K]

/-- The degree-d piece lies in the d-th power of the variable ideal. -/
theorem mem_variable_power (d : ℕ) (p : MvPolynomial σ K)
    (hp : p ∈ homogeneousSubmodule σ K d) :
    p ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ K))) ^ d := by
  have hspan : Submodule.span K (Set.range (X : σ → MvPolynomial σ K)) ≤
      (Ideal.span (Set.range (X : σ → MvPolynomial σ K))).restrictScalars K :=
    Submodule.span_le.mpr fun _ hx => Ideal.subset_span hx
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X] at hp
  induction d generalizing p with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ d ih =>
    rw [pow_succ] at hp ⊢
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb
      exact Ideal.mul_mem_mul (ih a ha) (hspan hb)
    · intro a b ha hb
      exact Submodule.add_mem _ ha hb

/-- Multiplication by a linear form shifts each homogeneous component by one. -/
theorem component_mul_linear (L : MvPolynomial σ K) (hL : L.IsHomogeneous 1)
    (d : ℕ) (a : MvPolynomial σ K) :
    homogeneousComponent (d + 1) (a * L) = homogeneousComponent d a * L := by
  induction a using MvPolynomial.induction_on' with
  | monomial e c =>
    have hm : (monomial e c).IsHomogeneous e.degree := isHomogeneous_monomial c rfl
    rw [homogeneousComponent_of_mem (hm.mul hL), homogeneousComponent_of_mem hm]
    by_cases h : d = e.degree
    · simp [h]
    · simp [h]
  | add p q hp hq =>
    rw [add_mul, map_add, map_add, hp, hq, add_mul]

/-- Cut the ideal decomposition to degree d+1. Each coefficient of a
linear form can then be chosen homogeneous of degree d. -/
theorem slice (I : Ideal (MvPolynomial σ K)) (L₁ L₂ : MvPolynomial σ K) (n : ℕ)
    (hI : ∀ p ∈ I, ∀ k, homogeneousComponent k p ∈ I)
    (h₁ : L₁.IsHomogeneous 1) (h₂ : L₂.IsHomogeneous 1)
    (hpow : (Ideal.span (Set.range (X : σ → MvPolynomial σ K))) ^ (n + 1) ≤
      I ⊔ Ideal.span {L₁, L₂}) :
    ∀ d : ℕ, n ≤ d → ∀ p ∈ homogeneousSubmodule σ K (d + 1),
      ∃ q₁ ∈ homogeneousSubmodule σ K d, ∃ q₂ ∈ homogeneousSubmodule σ K d,
        p - L₁ * q₁ - L₂ * q₂ ∈ I := by
  intro d hd p hp
  have hmem : p ∈ I ⊔ Ideal.span {L₁, L₂} :=
    hpow (Ideal.pow_le_pow_right (Nat.succ_le_succ hd) (mem_variable_power (d + 1) p hp))
  obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hs
  have heq := congrArg (homogeneousComponent (d + 1) :
    MvPolynomial σ K →ₗ[K] MvPolynomial σ K) hrs
  rw [map_add, map_add, component_mul_linear L₁ h₁, component_mul_linear L₂ h₂,
    homogeneousComponent_eq_self hp] at heq
  refine ⟨homogeneousComponent d a, homogeneousComponent_mem d a,
    homogeneousComponent d b, homogeneousComponent_mem d b, ?_⟩
  have hdiff : p - L₁ * homogeneousComponent d a - L₂ * homogeneousComponent d b =
      homogeneousComponent (d + 1) r := by
    rw [← heq]
    ring
  rw [hdiff]
  exact hI r hr (d + 1)

end Q476.GeomPencilSlice
