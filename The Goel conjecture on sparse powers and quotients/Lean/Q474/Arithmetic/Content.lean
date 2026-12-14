import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Q474.Arithmetic.Hadamard

/-! Coefficient content in a group algebra over a GCD domain. -/
namespace Q474.Arithmetic
open MonoidAlgebra
variable {R Γ : Type*} [CommRing R] [CommGroup Γ]

theorem constant_dvd_iff (c : R) (P : MonoidAlgebra R Γ) :
    single (1 : Γ) c ∣ P ↔ ∀ γ, c ∣ P.coeff γ := by
  constructor
  · rintro ⟨Q, rfl⟩ γ
    rw [coeff_single_one_mul]
    exact dvd_mul_right _ _
  · intro h
    have hp : single (1 : Γ) c ∣ P.coeff.sum single := by
      unfold Finsupp.sum
      apply Finset.dvd_sum
      intro γ _
      obtain ⟨b, hb⟩ := h γ
      exact ⟨single γ b, by rw [single_mul_single, one_mul, hb]⟩
    rw [sum_coeff_single] at hp
    exact hp

variable [IsDomain R] [NormalizedGCDMonoid R]

noncomputable def coefficientContent (P : MonoidAlgebra R Γ) : R :=
  P.coeff.support.gcd (fun γ => P.coeff γ)

omit [CommGroup Γ] [IsDomain R] in
theorem content_dvd_coeff (P : MonoidAlgebra R Γ) (γ : Γ) :
    coefficientContent P ∣ P.coeff γ := by
  by_cases h : P.coeff γ = 0
  · rw [h]
    exact dvd_zero _
  exact Finset.gcd_dvd (Finsupp.mem_support_iff.mpr h)

omit [IsDomain R] in
theorem content_dvd_iff (P : MonoidAlgebra R Γ) (c : R) :
    c ∣ coefficientContent P ↔ single (1 : Γ) c ∣ P := by
  rw [constant_dvd_iff]
  exact ⟨fun h γ => h.trans (content_dvd_coeff P γ),
    fun h => Finset.dvd_gcd fun γ _ => h γ⟩

omit [IsDomain R] in
theorem content_ne_zero {P : MonoidAlgebra R Γ} (hP : P ≠ 0) :
    coefficientContent P ≠ 0 := by
  intro h
  obtain ⟨Q, hQ⟩ := (content_dvd_iff P _).mp (dvd_refl (coefficientContent P))
  rw [h, single_zero, zero_mul] at hQ
  exact hP hQ

theorem primitive_part {P : MonoidAlgebra R Γ} (hP : P ≠ 0) :
    ∃ Q : MonoidAlgebra R Γ, P = single (1 : Γ) (coefficientContent P) * Q ∧
      ∀ c : R, single (1 : Γ) c ∣ Q → IsUnit c := by
  obtain ⟨Q, hQ⟩ := (content_dvd_iff P _).mp (dvd_refl (coefficientContent P))
  refine ⟨Q, hQ, ?_⟩
  rintro c ⟨T, hT⟩
  have h : coefficientContent P * c ∣ coefficientContent P := by
    apply (content_dvd_iff P _).mpr
    refine ⟨T, ?_⟩
    calc
      P = single (1 : Γ) (coefficientContent P) * (single 1 c * T) := hQ.trans (by rw [hT])
      _ = single 1 (coefficientContent P * c) * T := by
        rw [← mul_assoc, single_mul_single, one_mul]
  obtain ⟨x, hx⟩ := h
  have hx' : c * x = 1 := by
    apply mul_left_cancel₀ (content_ne_zero hP)
    rw [mul_one, ← mul_assoc, ← hx]
  exact ⟨⟨c, x, hx', (mul_comm _ _).trans hx'⟩, rfl⟩

omit [IsDomain R] in
theorem merged_coefficient_multiplier {P Q F : MonoidAlgebra R Γ}
    (hP : P = single (1 : Γ) (coefficientContent P) * Q)
    (hF : Q ∣ F) (γ : Γ) :
    ∃ H : MonoidAlgebra R Γ, single (1 : Γ) (P.coeff γ) * F = P * H := by
  apply hadamard_of_content_dvd hP hF
  obtain ⟨c, hc⟩ := content_dvd_coeff P γ
  exact ⟨single 1 c, by rw [single_mul_single, one_mul, hc]⟩

end Q474.Arithmetic
