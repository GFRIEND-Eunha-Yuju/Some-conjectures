import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Units.Basic

/-!
The algebraic quotient test of §6. The common index type lists genuine factors.
The scalar polynomial content of the denominator is kept outside this product.
-/

namespace Q474.Arithmetic
open scoped BigOperators

variable {R ι : Type*} [CommRing R]

section Products
variable [Fintype ι]

/-- Subtract the denominator exponents to construct the quotient. -/
theorem hadamard_product_split (p : ι → R) (f g : ι → ℕ)
    (h : ∀ i, g i ≤ f i) :
    (∏ i, p i ^ f i) = (∏ i, p i ^ g i) * ∏ i, p i ^ (f i - g i) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.add_sub_of_le (h i)]

/-- The explicit quotient includes the inverse of the denominator unit. -/
theorem hadamard_explicit_quotient (p : ι → R) (f g : ι → ℕ)
    (a : R) (u : Rˣ) (h : ∀ i, g i ≤ f i) :
    a * (∏ i, p i ^ f i) =
      ((u : R) * ∏ i, p i ^ g i) *
        (a * (↑(u⁻¹) : R) * ∏ i, p i ^ (f i - g i)) := by
  rw [hadamard_product_split p f g h]
  calc
    _ = ((u : R) * (↑(u⁻¹) : R)) *
          (a * ((∏ i, p i ^ g i) * ∏ i, p i ^ (f i - g i))) := by
            rw [Units.mul_inv, one_mul]
    _ = _ := by ac_rfl

/-- The numerator prefactor can include arbitrary polynomial factors, even zero. -/
theorem hadamard_quotient_of_le (p : ι → R) (f g : ι → ℕ)
    (a u : R) (hu : IsUnit u) (h : ∀ i, g i ≤ f i) :
    ∃ H : R, a * (∏ i, p i ^ f i) = (u * ∏ i, p i ^ g i) * H := by
  obtain ⟨v, rfl⟩ := hu
  exact ⟨_, hadamard_explicit_quotient p f g a v h⟩

/-- Failure of divisibility selects a genuine factor in excess in the denominator. -/
theorem hadamard_excess_of_not_dvd (p : ι → R) (f g : ι → ℕ)
    (a u : R) (hu : IsUnit u)
    (h : ¬ (u * ∏ i, p i ^ g i) ∣ (a * ∏ i, p i ^ f i)) :
    ∃ i, f i < g i := by
  by_contra hn
  exact h (hadamard_quotient_of_le p f g a u hu
    (fun i => Nat.le_of_not_lt (fun hi => hn ⟨i, hi⟩)))

end Products

/-- Restore the polynomial content after dividing by the primitive part. -/
theorem hadamard_content_identity {F G C Gstar H : R}
    (hG : G = C * Gstar) (hF : F = Gstar * H) :
    C * F = G * H := by
  rw [hG, hF, mul_assoc]

/-- Any multiple of the content works, including every merged coefficient. -/
theorem hadamard_replace_multiplier {F G C Q H b : R}
    (h : C * F = G * H) (hQ : Q = C * b) :
    Q * F = G * (b * H) := by
  calc
    _ = b * (C * F) := by rw [hQ]; ac_rfl
    _ = b * (G * H) := by rw [h]
    _ = _ := by ac_rfl

theorem hadamard_of_content_dvd {F G C Gstar Q : R}
    (hG : G = C * Gstar) (hF : Gstar ∣ F) (hQ : C ∣ Q) :
    ∃ H : R, Q * F = G * H := by
  obtain ⟨J, hJ⟩ := hF
  obtain ⟨b, hb⟩ := hQ
  exact ⟨b * J, hadamard_replace_multiplier (hadamard_content_identity hG hJ) hb⟩

section Domain
variable [IsDomain R]

/-- A fixed multiplier determines at most one quotient for a nonzero denominator. -/
theorem hadamard_quotient_unique {F G Q H J : R} (hG : G ≠ 0)
    (hH : Q * F = G * H) (hJ : Q * F = G * J) : H = J :=
  mul_left_cancel₀ hG (hH.symm.trans hJ)

theorem hadamard_content_iff {F G C Gstar : R}
    (hG : G = C * Gstar) (hC : C ≠ 0) :
    (∃ H : R, C * F = G * H) ↔ Gstar ∣ F := by
  constructor
  · rintro ⟨H, hH⟩
    rw [hG, mul_assoc] at hH
    exact ⟨H, mul_left_cancel₀ hC hH⟩
  · rintro ⟨H, hH⟩
    exact ⟨H, hadamard_content_identity hG hH⟩

/-- After the primitive quotient is found, testing any prescribed multiplier
amounts to a divisibility test by the content. This also covers powers of Q. -/
theorem hadamard_prescribed_iff {F G C Gstar J : R}
    (hG : G = C * Gstar) (hF : F = Gstar * J) (hne : Gstar ≠ 0) (Q : R) :
    (∃ H : R, Q * F = G * H) ↔ C ∣ Q * J := by
  have h (H : R) : Q * F = G * H ↔ Q * J = C * H := by
    rw [hG, hF, mul_left_comm Q Gstar J, mul_comm C Gstar, mul_assoc Gstar C H]
    exact ⟨mul_left_cancel₀ hne, congrArg (Gstar * ·)⟩
  exact exists_congr h

end Domain
end Q474.Arithmetic
