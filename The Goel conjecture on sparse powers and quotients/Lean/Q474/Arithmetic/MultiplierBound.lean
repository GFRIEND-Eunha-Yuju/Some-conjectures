import Q474.Arithmetic.Content
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Prime.Lemmas

/-! A prescribed multiplier needs only one bounded divisibility test.
No irreducible factorization is required by the resulting test. -/
namespace Q474.Arithmetic
open Polynomial MonoidAlgebra
variable {K Γ : Type*} [Field K] [CommGroup Γ]

theorem polynomial_power_cut (D Q J : Polynomial K) (n : ℕ)
    (hD : D ≠ 0) (h : D ∣ Q ^ n * J) : D ∣ Q ^ D.natDegree * J := by
  classical
  induction D using UniqueFactorizationMonoid.induction_on_prime generalizing J with
  | h₁ => exact (hD rfl).elim
  | h₂ x hx => exact hx.dvd
  | h₃ a p ha hp ih =>
    rw [natDegree_mul hp.ne_zero ha, pow_add, mul_assoc]
    by_cases hq : p ∣ Q
    · have hdeg : 1 ≤ p.natDegree := by
        by_contra hh
        have hz : p.natDegree = 0 := by omega
        have he := eq_C_of_natDegree_eq_zero hz
        have hc : p.coeff 0 ≠ 0 := by
          intro he'
          exact hp.ne_zero (he.trans (by rw [he', map_zero]))
        apply hp.not_isUnit
        rw [he]
        exact (isUnit_iff_ne_zero.mpr hc).map Polynomial.C
      have h₁ : p ∣ Q ^ p.natDegree :=
        hq.trans (by simpa only [pow_one] using pow_dvd_pow Q hdeg)
      have h₂ := ih J ha ((dvd_mul_left a p).trans h)
      exact mul_dvd_mul h₁ h₂
    · have hJ : p ∣ J := (hp.dvd_or_dvd ((dvd_mul_right p a).trans h)).resolve_left
        (fun hh => hq (hp.dvd_of_dvd_pow hh))
      obtain ⟨T, rfl⟩ := hJ
      have ht : a ∣ Q ^ n * T := by
        obtain ⟨U, hu⟩ := h
        rw [mul_left_comm, mul_assoc p a] at hu
        exact ⟨U, mul_left_cancel₀ hp.ne_zero hu⟩
      have hd := mul_dvd_mul (dvd_refl p) (ih T ha ht)
      rw [mul_left_comm (Q ^ a.natDegree) p]
      exact dvd_mul_of_dvd_right hd _

theorem polynomial_power_test (D Q J : Polynomial K) (hD : D ≠ 0) :
    (∃ n : ℕ, 0 < n ∧ D ∣ Q ^ n * J) ↔ D ∣ Q ^ (max 1 D.natDegree) * J := by
  constructor
  · rintro ⟨n, _, h⟩
    exact (polynomial_power_cut D Q J n hD h).trans
      (mul_dvd_mul (pow_dvd_pow _ (le_max_right _ _)) (dvd_refl _))
  · exact fun h => ⟨_, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), h⟩

theorem prescribed_power_test (D Q : Polynomial K) (hD : D ≠ 0)
    (J : MonoidAlgebra (Polynomial K) Γ) :
    (∃ n : ℕ, 0 < n ∧ single (1 : Γ) D ∣ single 1 (Q ^ n) * J) ↔
      single (1 : Γ) D ∣ single 1 (Q ^ (max 1 D.natDegree)) * J := by
  constructor
  · rintro ⟨n, hn, h⟩
    apply (constant_dvd_iff _ _).mpr
    intro γ
    have hh := (constant_dvd_iff _ _).mp h γ
    rw [coeff_single_one_mul] at hh ⊢
    exact (polynomial_power_test D Q _ hD).mp ⟨n, hn, hh⟩
  · exact fun h => ⟨_, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), h⟩

/-- After division by the primitive part, one bounded exponent settles
existence of a power of any prescribed original coefficient. -/
theorem prescribed_identity_test [IsDomain (MonoidAlgebra (Polynomial K) Γ)]
    (F G D J : MonoidAlgebra (Polynomial K) Γ)
    (c q : Polynomial K) (hc : c ≠ 0)
    (hG : G = single (1 : Γ) c * D) (hF : F = D * J) (hD : D ≠ 0) :
    (∃ n : ℕ, 0 < n ∧ ∃ H : MonoidAlgebra (Polynomial K) Γ,
      single 1 (q ^ n) * F = G * H) ↔
      ∃ H : MonoidAlgebra (Polynomial K) Γ,
        single 1 (q ^ (max 1 c.natDegree)) * F = G * H := by
  simp only [hadamard_prescribed_iff hG hF hD]
  exact prescribed_power_test c q hc J

end Q474.Arithmetic
