import Q474.Arithmetic.QuotientObstruction
import Q474.Arithmetic.ConstantPrime
import Q474.Arithmetic.PisotProgression
import Q474.Decision.LaurentSupport
import Q474.Decision.LaurentUFD
import Q474.Decision.JointFactors

open Filter OAI.NumberTheory.Transcendence.Arith MonoidAlgebra
namespace Q474.Arithmetic
open scoped Classical NumberField
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {n : ℕ}
local notation "Λ" => Multiplicative (α → ℤ)
local notation "R" => MonoidAlgebra K Λ

set_option maxHeartbeats 2000000 in
theorem simple_prime_tail (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (p : Fin n → R) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (c u : K) (hc : c ≠ 0) (hu : u ≠ 0) :
    ∀ᶠ m : ℕ in atTop, (∀ i, orbitEval (RingHom.id K) χ m (p i) ≠ 0) ∧
      PisotIsolated c u (fun i m => orbitEval (RingHom.id K) χ m (p i)) m := by
  have hq := fun i => constant_prime (hp i)
  apply Eventually.and
  · apply eventually_all.mpr
    intro j
    simpa only [constant_eval] using
      recurrence_nonzero_eventually g hg hind χ hχ hinj _ (hq j).ne_zero
  · unfold PisotIsolated
    apply eventually_all.mpr
    intro i
    have hgood : ∀ᶠ v : FinPlace K in cofinite, ∀ m : ℕ, 0 < m → v.valuation K (m : K) = 1 →
        (Counter.placeOrder v K).ord c = 0 ∧ (Counter.placeOrder v K).ord u = 0 := by
      filter_upwards [eventually_cofinite.mpr (Counter.finite_nonunits hc),
        eventually_cofinite.mpr (Counter.finite_nonunits hu)] with v hvc hvu m _ _
      change v.valuation K c = 1 at hvc
      change v.valuation K u = 1 at hvu
      simp [Counter.placeOrder,hvc,hvu]
    have h := isolated_recurrence g hg hind χ hχ hinj
      (fun j => mapRingHom Λ Polynomial.C (p j)) hq
      (fun j k h => constant_not_associated (hd j k h)) i
      (by rw [constant_support]; exact Decision.laurent_prime_support (hp i))
      (fun v _ => (Counter.placeOrder v K).ord c = 0 ∧ (Counter.placeOrder v K).ord u = 0) hgood
    filter_upwards [h] with m hm
    obtain ⟨v,⟨hvc,hvu⟩,h1,h0⟩ := hm
    exact ⟨Counter.placeOrder v K,hvc,hvu,by rwa [constant_eval] at h1,
      fun j hj => by simpa only [constant_eval] using h0 j hj⟩

set_option maxHeartbeats 2400000 in
theorem pisot_class_bound (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (χ : Λ →* Kˣ) (hχ : ∀ b, (χ b : K) = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (w d : ℕ) (hd : 0 < d) (hdw : d ∣ w) (hlift : ∀ x, ∃ u : Kˣ, χ x = u ^ w)
    (P : R) (a : ℕ → K) (r : ℕ)
    (ha : ∀ m, orbitEval (RingHom.id K) ((Units.coeHom K).comp χ) m P = a (w * m + r)) :
    (∃ b : ℕ → K, SimpleRepresentation b ∧ ∀ m, b m ^ d = a (w * m + r)) ∨
      ∃ M : ℕ, ∀ m, (∃ y : K, y ^ d = a (w * m + r)) → m < M := by
  by_cases hz : P = 0
  · refine Or.inl ⟨fun _ => 0, ⟨0, fun m => (map_zero _).symm⟩, fun m => ?_⟩
    rw [zero_pow hd.ne', ← ha m, hz, map_zero]
  letI := Decision.laurent_field_ufd K α
  obtain ⟨l,p,e,_,t,_,ht,_,hp,hdis,_,he,_⟩ :=
    Decision.joint_factors hz (one_ne_zero : (1 : R) ≠ 0)
  obtain ⟨x,c,hc,hx⟩ := Decision.laurent_unit_single ht
  rw [hx] at he
  obtain ⟨u,hu⟩ := hlift x
  have hv : (χ x : K) = (u : K) ^ w := by rw [hu,Units.val_pow_eq_pow_val]
  obtain ⟨M,hM⟩ := eventually_atTop.1 (simple_prime_tail g hg hind
    ((Units.coeHom K).comp χ) hχ (fun _ _ h => hinj (Units.ext h)) p hp hdis c u hc u.ne_zero)
  rcases pisot_simple_dichotomy (a := a) r hc u.ne_zero hdw e
    (fun m => (ha m).symm.trans (pisot_progression_of_factorization χ P x hv p e he m))
    (fun j => simple_of_orbit χ (p j)) M (fun m hm => (hM m hm).1)
    (fun m hm => (hM m hm).2) with ⟨_,_,hs,hh⟩ | h
  · exact Or.inl ⟨_,hs,hh⟩
  · exact Or.inr ⟨M,h⟩

end Q474.Arithmetic
