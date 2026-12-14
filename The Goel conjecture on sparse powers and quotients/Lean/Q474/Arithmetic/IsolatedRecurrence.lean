import Q474.Arithmetic.TorusUnitOrder
import Q474.Arithmetic.RecurrencePrime

open Filter OAI.NumberTheory.Transcendence.Arith Q474.Geometry
namespace Q474.Arithmetic
open scoped Classical NumberField
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {n : ℕ}
local notation "Λ" => Multiplicative (α → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ

set_option maxHeartbeats 2000000 in
theorem isolated_recurrence (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (p : Fin n → R) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (i : Fin n) (hi : 1 < (p i).coeff.support.card)
    (good : FinPlace K → ℕ → Prop)
    (hgood : ∀ᶠ v in cofinite, ∀ m : ℕ, 0 < m → v.valuation K (m : K) = 1 → good v m) :
    ∀ᶠ m : ℕ in atTop, ∃ v : FinPlace K, good v m ∧
      (Counter.placeOrder v K).ord (recurrenceEval χ m (p i)) = 1 ∧
      ∀ j, j ≠ i → (Counter.placeOrder v K).ord (recurrenceEval χ m (p j)) = 0 := by
  let J := {j : Fin n // ¬ p j ∣ clockElement K α}
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hx : IsUnit (torusEmbed (clockElement K α)) := by
    rw [torusEmbed_clock]
    exact (torusMonomial K (Pi.basisFun ℤ (Option α) none)).isUnit
  have hbad : ∀ᶠ v : FinPlace K in cofinite, ∀ j, p j ∣ clockElement K α →
      ∀ m : ℕ, 0 < m → v.valuation K (m : K) = 1 →
        (Counter.placeOrder v K).ord (recurrenceEval χ m (p j)) = 0 := by
    apply eventually_all.mpr
    intro j
    by_cases h : p j ∣ clockElement K α
    · have hu : IsUnit (torusEmbed (p j)) :=
        isUnit_of_dvd_one ((map_dvd torusEmbed h).trans hx.dvd)
      filter_upwards [torus_unit_order g hg χ hχ (p j) hu] with v hv _
      exact hv
    · exact Eventually.of_forall fun _ hj => (h hj).elim
  have ht : ¬ p i ∣ clockElement K α :=
    genuine_not_dvd_single (p i) hi _ _ Polynomial.X_ne_zero
  obtain ⟨k,hk⟩ := e.surjective ⟨i,ht⟩
  have he : (e k).val = i := congrArg Subtype.val hk
  have hS := eventually_cofinite.mp (hgood.and hbad)
  obtain ⟨B,hB⟩ := recurrence_prime g hg hind χ hχ hinj (fun j => p (e j).val)
    (fun j => hp _) (fun j l h => hd _ _ (fun he => h (e.injective (Subtype.ext he))))
    (fun j => (e j).property) k (by rw [he]; exact hi) hS.toFinset
  filter_upwards [eventually_gt_atTop B] with m hm
  obtain ⟨v,hv,hu,hone,ho⟩ := hB m hm
  rw [he] at hone
  have hv' := not_not.mp (mt hS.mem_toFinset.mpr hv)
  refine ⟨v,hv'.1 m (Nat.zero_lt_of_lt hm) hu,hone,?_⟩
  intro j hj
  by_cases ht' : p j ∣ clockElement K α
  · exact hv'.2 j ht' m (Nat.zero_lt_of_lt hm) hu
  obtain ⟨l,hl⟩ := e.surjective ⟨j,ht'⟩
  have he' : (e l).val = j := congrArg Subtype.val hl
  have hn : l ≠ k := fun h => hj (he'.symm.trans ((congrArg (fun a => (e a).val) h).trans he))
  simpa only [he'] using ho l hn

end Q474.Arithmetic
