import Q474.Arithmetic.IsolatedRecurrence
import Q474.Arithmetic.Content
import Q474.Counter.ConcreteOrder

open Filter OAI.NumberTheory.Transcendence.Arith Q474.Geometry MonoidAlgebra
namespace Q474.Arithmetic
open scoped Classical NumberField
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {n : ℕ}
local notation "Λ" => Multiplicative (α → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ

theorem primitive_factor_support {A Γ : Type} [CommRing A] [CommGroup Γ]
    {D P : MonoidAlgebra A Γ} (hp : Prime P) (hd : P ∣ D)
    (hprim : ∀ c : A, single (1 : Γ) c ∣ D → IsUnit c) :
    1 < P.coeff.support.card := by
  have hn : 0 < P.coeff.support.card := Finset.card_pos.mpr
    (Finsupp.support_nonempty_iff.mpr (fun h => hp.ne_zero (coeff_eq_zero.mp h)))
  by_contra! h
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show P.coeff.support.card = 1 by omega)
  have he : P = single a (P.coeff a) := by
    conv => lhs; rw [← sum_coeff_single P, Finsupp.sum, ha, Finset.sum_singleton]
  obtain ⟨u,hu⟩ := hprim (P.coeff a) ((constant_dvd_iff _ P).mpr
    (fun b => by
      by_cases hb : b = a
      · rw [hb]
      · rw [Finsupp.notMem_support_iff.mp (show b ∉ P.coeff.support by simp [ha,hb])]
        exact dvd_zero _ ) |>.trans hd)
  apply hp.not_unit
  apply isUnit_of_dvd_one
  refine ⟨single a⁻¹ (↑(u⁻¹) : A), ?_⟩
  conv => rhs; lhs; rw [he, ← hu]
  rw [single_mul_single, mul_inv_cancel, Units.mul_inv, ← one_def]

theorem recurrence_nonzero_eventually (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (p : R) (hp : p ≠ 0) :
    ∀ᶠ m in atTop, recurrenceEval χ m p ≠ 0 := by
  obtain ⟨B,hB⟩ := recurrence_nonzero g hg hind χ hχ hinj p hp
  exact (eventually_gt_atTop B).mono hB

set_option maxHeartbeats 2400000 in
theorem quotient_prime_obstruction (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (S : Set (FinPlace K)) (hS : S.Finite)
    (p : Fin n → R) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (a u C : R) (ha : IsUnit a) (hu : IsUnit u) (f e : Fin n → ℕ)
    (i : Fin n) (hi : 1 < (p i).coeff.support.card) (hex : f i < e i) :
    ∀ᶠ m in atTop, let ev := recurrenceEval χ m
      ev (C * (u * ∏ j, p j ^ e j)) ≠ 0 →
      ev (a * ∏ j, p j ^ f j) / ev (C * (u * ∏ j, p j ^ e j)) ∉ S.integer K := by
  have hv := isolated_recurrence g hg hind χ hχ hinj p hp hd i hi
    (fun v m => v ∉ S ∧ (Counter.placeOrder v K).ord (recurrenceEval χ m a) = 0 ∧
      (Counter.placeOrder v K).ord (recurrenceEval χ m u) = 0 ∧
      0 ≤ (Counter.placeOrder v K).ord (recurrenceEval χ m C)) (by
      filter_upwards [hS.compl_mem_cofinite, torus_unit_order g hg χ hχ a (ha.map torusEmbed),
        torus_unit_order g hg χ hχ u (hu.map torusEmbed),torus_integral_base g hg (torusEmbed C)]
        with v hv h1 h2 h3 m hm hm'
      refine ⟨hv,h1 m hm hm',h2 m hm hm', Counter.placeOrder_nonneg_of_integral v ?_⟩
      rw [← torusEmbed_eval g hg χ hχ m hm]
      exact h3 m hm hm')
  have hn : ∀ᶠ m in atTop, ∀ j, recurrenceEval χ m (p j) ≠ 0 :=
    eventually_all.mpr fun j => recurrence_nonzero_eventually g hg hind χ hχ hinj _ (hp j).ne_zero
  filter_upwards [hv,hn] with m hm hn
  obtain ⟨v,⟨hvs,hva,hvu,hc⟩,h1,h0⟩ := hm
  intro ev hden hint
  have ht := Counter.placeOrder_nonneg_of_mem_integer hint v hvs
  have ha' := (ha.map ev).ne_zero
  have hu' := (hu.map ev).ne_zero
  have hprod (r : Fin n → ℕ) : ev (∏ j, p j ^ r j) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [map_pow]; exact pow_ne_zero _ (hn j)
  have hnum : ev (a * ∏ j, p j ^ f j) ≠ 0 := by rw [map_mul]; exact mul_ne_zero ha' (hprod f)
  rw [map_mul] at hden
  rw [(Counter.placeOrder v K).at_div hnum (by rw [map_mul]; exact hden), map_mul ev C,
    (Counter.placeOrder v K).mul (left_ne_zero_of_mul hden) (right_ne_zero_of_mul hden)] at ht
  simp only [map_mul, map_prod, map_pow] at ht
  rw [(Counter.placeOrder v K).at_isolated ha' hva (fun j => ev (p j)) f hn i h1 h0,
    (Counter.placeOrder v K).at_isolated hu' hvu (fun j => ev (p j)) e hn i h1 h0] at ht
  change 0 ≤ (Counter.placeOrder v K).ord (ev C) at hc
  omega

end Q474.Arithmetic
