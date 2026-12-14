import Q474.TorusPrime
import Q474.Counter.TorusSupport
import Q474.Arithmetic.PureMultiplier
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Order.Group.Int

open OAI.NumberTheory.Transcendence.Arith Q474.Geometry
namespace Q474.Arithmetic
open scoped Classical NumberField
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {n : ℕ}
local notation "Λ" => Multiplicative (α → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ

theorem recurrence_nonzero (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hi : Function.Injective χ)
    (p : R) (hp : p ≠ 0) :
    ∃ B : ℕ, ∀ m : ℕ, B < m → recurrenceEval χ m p ≠ 0 := by
  obtain ⟨B,hB⟩ := torus_nonzero g hg hind (torusEmbed p)
    ((map_ne_zero_iff _ (torusEmbed_injective g hg χ hχ hi)).mpr hp)
  refine ⟨B,fun m hm => ?_⟩
  rw [← torusEmbed_eval g hg χ hχ m (Nat.zero_lt_of_lt hm)]
  exact hB m hm

theorem embed_primes (g : α → K) (hg : ∀ i, g i ≠ 0)
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (p : Fin n → R) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (ht : ∀ i, ¬ p i ∣ clockElement K α) :
    (∀ i, Prime (torusEmbed (p i))) ∧
      (∀ i j, i ≠ j → ¬ Associated (torusEmbed (p i)) (torusEmbed (p j))) := by
  have hu : IsUnit (torusEmbed (clockElement K α)) := by
    rw [torusEmbed_clock]
    exact (torusMonomial K (Pi.basisFun ℤ (Option α) none)).isUnit
  have he := torusEmbed_injective g hg χ hχ hinj
  refine ⟨fun i => clear_prime _ _ he torusEmbed_den hu (hp i) (ht i), ?_⟩
  intro i j hij hass
  apply hd i j hij
  apply (hp i).irreducible.associated_of_dvd (hp j).irreducible
  exact (clear_prime_dvd _ _ he torusEmbed_den (hp i) (ht i)).mp hass.dvd

set_option maxHeartbeats 1800000 in
theorem recurrence_prime (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (p : Fin n → R) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (ht : ∀ i, ¬ p i ∣ clockElement K α)
    (i : Fin n) (hi : 1 < (p i).coeff.support.card) (S : Finset (FinPlace K)) :
    ∃ B : ℕ, ∀ m : ℕ, B < m →
      ∃ v : FinPlace K, v ∉ S ∧ v.valuation K (m : K) = 1 ∧
        (Counter.placeOrder v K).ord (recurrenceEval χ m (p i)) = 1 ∧
        ∀ j, j ≠ i → (Counter.placeOrder v K).ord (recurrenceEval χ m (p j)) = 0 := by
  obtain ⟨hprime,hdis⟩ := embed_primes g hg χ hχ hinj p hp hd ht
  have hs : 1 < ((torusEmbed (p i)).coeff.support.image (fun w => w ∘ some)).card := by
    obtain ⟨a,ha,b,hb,hne⟩ := Finset.one_lt_card.mp hi
    obtain ⟨u,hu,eu⟩ := Counter.torusEmbed_support (p i) a ha
    obtain ⟨w,hw,ew⟩ := Counter.torusEmbed_support (p i) b hb
    refine Finset.one_lt_card.mpr ⟨a.toAdd,Finset.mem_image.mpr ⟨u,hu,eu⟩,
      b.toAdd,Finset.mem_image.mpr ⟨w,hw,ew⟩,fun h => hne ?_⟩
    exact congrArg Multiplicative.ofAdd h
  obtain ⟨B,hB⟩ := torus_prime g hg hind (fun j => torusEmbed (p j)) hprime hdis i hs S
  refine ⟨B,fun m hm => ?_⟩
  simpa only [torusEmbed_eval g hg χ hχ m (Nat.zero_lt_of_lt hm)] using hB m hm

end Q474.Arithmetic
