import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

namespace Q478.External

variable {O R ι ρ κ : Type*} [CommRing O] [IsLocalRing O] [CommRing R]

theorem local_unit_of_span_eq_top (x : κ → O) (h : Ideal.span (Set.range x) = ⊤) :
    ∃ j, IsUnit (x j) := by
  by_contra hn
  have hle : Ideal.span (Set.range x) ≤ IsLocalRing.maximalIdeal O := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change ¬ IsUnit (x j)
    exact fun hj => hn ⟨j, hj⟩
  have hone : (1 : O) ∈ IsLocalRing.maximalIdeal O := hle (by simp [h])
  change ¬ IsUnit (1 : O) at hone
  exact hone isUnit_one

open MvPolynomial

theorem positive_projective_unit [Fintype ρ] [Fintype κ] (φ : R →+* O) (y : ι → O)
    (P : ρ → MvPolynomial ι R) (H U : κ → MvPolynomial ι R) (V : ρ → MvPolynomial ι R)
    (i : ι) (d : ℕ) (hi : y i = 1)
    (h : (∑ j, U j * H j) + (∑ l, V l * P l) = X i ^ d)
    (hp : ∀ l, (P l).eval₂ φ y = 0) : ∃ j, IsUnit ((H j).eval₂ φ y) := by
  have he := congrArg (eval₂Hom φ y) h
  have hp' : ∀ l, eval₂Hom φ y (P l) = 0 := hp
  simp only [map_add, map_sum, map_mul, hp', mul_zero, Finset.sum_const_zero, add_zero,
    map_pow, eval₂Hom_X', hi, one_pow] at he
  apply local_unit_of_span_eq_top (fun j => (H j).eval₂ φ y)
  refine Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
  rw [← he]
  exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

#print axioms local_unit_of_span_eq_top
#print axioms positive_projective_unit
end Q478.External
