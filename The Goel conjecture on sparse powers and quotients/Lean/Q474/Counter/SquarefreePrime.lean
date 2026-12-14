import Q474.Arithmetic.SimplePrimeTail
import Q474.Counter.OrbitFactor

open Filter OAI.NumberTheory.Transcendence.Arith MonoidAlgebra Q474.Arithmetic
namespace Q474.Counter
open scoped Classical NumberField
variable {K α : Type} [Field K] [NumberField K] [Fintype α]
local notation "Λ" => Multiplicative (α → ℤ)
local notation "R" => MonoidAlgebra K Λ

set_option maxHeartbeats 2400000 in
theorem squarefree_prime_tail (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (P : R) (hs : Squarefree P) (hcard : 1 < P.coeff.support.card) :
    ∀ᶠ m : ℕ in atTop, ∃ v : FinPlace K,
      (placeOrder v K).ord (orbitEval (RingHom.id K) χ m P) = 1 := by
  have hn : P ≠ 0 := by
    intro h
    simp [h] at hcard
  have hu : ¬ IsUnit P := by
    intro h
    obtain ⟨x,c,hc,he⟩ := Decision.laurent_unit_single h
    rw [he,coeff_single,Finsupp.support_single_ne_zero _ hc,Finset.card_singleton] at hcard
    exact (lt_irrefl _ hcard)
  let _ := Decision.laurent_field_ufd K α
  obtain ⟨n,p,e,_,a,_,ha,_,hp,hd,_,he,_⟩ :=
    Decision.joint_factors hn (one_ne_zero : (1 : R) ≠ 0)
  obtain ⟨i,hi⟩ := exists_exponent_one_of_squarefree ha p e (he ▸ hs) (he ▸ hu)
  have hq := fun j => constant_prime (hp j)
  have hx := isolated_recurrence g hg hind χ hχ hinj
    (fun j => mapRingHom Λ Polynomial.C (p j)) hq
    (fun j k h => constant_not_associated (hd j k h)) i
    (by rw [constant_support]; exact Decision.laurent_prime_support (hp i))
    (fun v m => (placeOrder v K).ord (orbitEval (RingHom.id K) χ m a) = 0) (by
      have hv := torus_unit_order g hg χ hχ (mapRingHom Λ Polynomial.C a)
        ((ha.map (mapRingHom Λ Polynomial.C)).map torusEmbed)
      simpa only [constant_eval] using hv)
  have hz : ∀ᶠ m : ℕ in atTop, ∀ j, orbitEval (RingHom.id K) χ m (p j) ≠ 0 :=
    (simple_prime_tail g hg hind χ hχ hinj p hp hd 1 1 one_ne_zero one_ne_zero).mono
      fun _ h => h.1
  filter_upwards [hx,hz] with m hm hne
  obtain ⟨v,hva,h1,h0⟩ := hm
  simp only [constant_eval] at h1 h0
  refine ⟨v,?_⟩
  rw [he, map_mul, map_prod]
  simp only [map_pow]
  rw [(placeOrder v K).at_isolated (ha.map (orbitEval (RingHom.id K) χ m)).ne_zero hva
    (fun j => orbitEval (RingHom.id K) χ m (p j)) e hne i h1 h0,hi,Nat.cast_one]

end Q474.Counter
