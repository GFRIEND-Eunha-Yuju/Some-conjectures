import Q474.Arithmetic.Hadamard
import Mathlib.Algebra.Prime.Lemmas

/-!
§6. A multiplier for a quotient must supply every missing prime power.
In particular a multiplier avoiding all genuine factors cannot repair a
failure of divisibility by the primitive denominator.
-/

namespace Q474.Arithmetic
open scoped BigOperators

variable {R ι : Type*} [CommRing R]

private theorem prime_avoids_product {q : R} (hq : Prime q)
    (s : Finset ι) (v : ι → R) (h : ∀ j ∈ s, ¬ q ∣ v j) :
    ¬ q ∣ ∏ j ∈ s, v j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact hq.not_dvd_one
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact hq.not_dvd_mul (h j (Finset.mem_insert_self j s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

variable [IsDomain R] [Fintype ι]

/-- Only the selected factor needs to be prime. The entire denominator
prefactor, including its content, may be arbitrary. -/
theorem hadamard_missing_power_dvd (p : ι → R) (f g : ι → ℕ)
    (a b Q H : R) (i : ι) (hp : Prime (p i))
    (ha : ¬ p i ∣ a) (hrest : ∀ j, j ≠ i → ¬ p i ∣ p j)
    (h : Q * (a * ∏ j, p j ^ f j) = (b * ∏ j, p j ^ g j) * H) :
    p i ^ (g i - f i) ∣ Q := by
  classical
  by_cases hle : g i ≤ f i
  · rw [Nat.sub_eq_zero_of_le hle, pow_zero]
    exact one_dvd Q
  have hfg := Nat.le_of_lt (Nat.lt_of_not_ge hle)
  let rest (e : ι → ℕ) := ∏ j ∈ Finset.univ.erase i, p j ^ e j
  have splitAt (e : ι → ℕ) : (∏ j, p j ^ e j) = p i ^ e i * rest e :=
    (Finset.mul_prod_erase Finset.univ (fun j => p j ^ e j) (Finset.mem_univ i)).symm
  have hfree : ¬ p i ∣ rest f := by
    apply prime_avoids_product hp (Finset.univ.erase i) (fun j => p j ^ f j)
    intro j hj hd
    exact hrest j (Finset.mem_erase.mp hj).1 (hp.dvd_of_dvd_pow hd)
  have hpow : p i ^ g i = p i ^ f i * p i ^ (g i - f i) := by
    rw [← pow_add, Nat.add_sub_of_le hfg]
  rw [splitAt f, splitAt g, hpow] at h
  apply hp.pow_dvd_of_dvd_mul_right _ (hp.not_dvd_mul ha hfree)
  refine ⟨b * rest g * H, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (f i) hp.ne_zero)
  calc
    _ = Q * (a * (p i ^ f i * rest f)) := by ac_rfl
    _ = b * (p i ^ f i * p i ^ (g i - f i) * rest g) * H := h
    _ = _ := by
      rw [mul_left_comm b (p i ^ f i * p i ^ (g i - f i)) (rest g),
        mul_assoc (p i ^ f i * p i ^ (g i - f i)) (b * rest g) H,
        mul_assoc (p i ^ f i) (p i ^ (g i - f i)) (b * rest g * H)]

/-- A factor with excess multiplicity divides every successful multiplier. -/
theorem hadamard_excess_dvd_multiplier (p : ι → R) (f g : ι → ℕ)
    (a b Q H : R) (i : ι) (hp : Prime (p i))
    (ha : ¬ p i ∣ a) (hrest : ∀ j, j ≠ i → ¬ p i ∣ p j)
    (hlt : f i < g i)
    (h : Q * (a * ∏ j, p j ^ f j) = (b * ∏ j, p j ^ g j) * H) :
    p i ∣ Q := by
  have hpower := hadamard_missing_power_dvd p f g a b Q H i hp ha hrest h
  have hpos : 1 ≤ g i - f i := Nat.sub_pos_of_lt hlt
  simpa only [pow_one] using (pow_dvd_pow (p i) hpos).trans hpower

/-- For primes absent from the numerator prefactor, componentwise comparison
is necessary as well as sufficient for primitive divisibility. -/
theorem hadamard_dvd_iff_le (p : ι → R) (f g : ι → ℕ)
    (a u : R) (hu : IsUnit u) (hp : ∀ i, Prime (p i))
    (ha : ∀ i, ¬ p i ∣ a) (hrest : ∀ i j, j ≠ i → ¬ p i ∣ p j) :
    (u * ∏ i, p i ^ g i) ∣ (a * ∏ i, p i ^ f i) ↔ ∀ i, g i ≤ f i := by
  constructor
  · rintro ⟨H, hH⟩ i
    apply Nat.le_of_not_lt
    intro hlt
    exact (hp i).not_dvd_one (hadamard_excess_dvd_multiplier p f g a u 1 H i
      (hp i) (ha i) (hrest i) hlt ((one_mul _).trans hH))
  · exact hadamard_quotient_of_le p f g a u hu

/-- One missing factor obstructs every power of every multiplier avoiding
the genuine factors, independently of the polynomial content C. -/
theorem hadamard_no_multiplier_of_not_dvd (p : ι → R) (f g : ι → ℕ)
    (a u C Q : R) (hu : IsUnit u) (hp : ∀ i, Prime (p i))
    (ha : ∀ i, ¬ p i ∣ a) (hrest : ∀ i j, j ≠ i → ¬ p i ∣ p j)
    (hQ : ∀ i, ¬ p i ∣ Q)
    (h : ¬ (u * ∏ i, p i ^ g i) ∣ (a * ∏ i, p i ^ f i)) (n : ℕ) :
    ¬ ∃ H : R, Q ^ n * (a * ∏ i, p i ^ f i) =
      (C * (u * ∏ i, p i ^ g i)) * H := by
  obtain ⟨i, hlt⟩ := hadamard_excess_of_not_dvd p f g a u hu h
  rintro ⟨H, hH⟩
  rw [← mul_assoc C u] at hH
  exact hQ i ((hp i).dvd_of_dvd_pow (hadamard_excess_dvd_multiplier
    p f g a (C * u) (Q ^ n) H i (hp i) (ha i) (hrest i) hlt hH))

end Q474.Arithmetic
