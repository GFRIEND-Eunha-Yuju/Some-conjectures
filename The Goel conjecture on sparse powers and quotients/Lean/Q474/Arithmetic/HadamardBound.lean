import Q474.Arithmetic.QuotientObstruction
import Q474.Decision.JointFactors
import Q474.Decision.LaurentUFD

open Filter OAI.NumberTheory.Transcendence.Arith MonoidAlgebra
namespace Q474.Arithmetic
open scoped Classical NumberField
variable {K α : Type} [Field K] [NumberField K] [Fintype α]
local notation "Λ" => Multiplicative (α → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ

set_option maxHeartbeats 1800000 in
theorem quotient_nondivision_bound (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (S : Set (FinPlace K)) (hS : S.Finite)
    (F D C : R) (hD : D ≠ 0) (hprim : ∀ c : Polynomial K, single (1 : Λ) c ∣ D → IsUnit c)
    (h : ¬ D ∣ F) :
    ∃ M : ℕ, ∀ m : ℕ, recurrenceEval χ m (C * D) ≠ 0 →
      recurrenceEval χ m F / recurrenceEval χ m (C * D) ∈ S.integer K → m < M := by
  letI := Decision.laurent_polynomial_ufd K α
  have hF : F ≠ 0 := fun he => h (he.symm ▸ dvd_zero _)
  obtain ⟨n,p,e,f,u,a,hu,ha,hp,hd,_,he,hf,hdiv⟩ := Decision.joint_factors hD hF
  obtain ⟨i,hi⟩ := not_forall.mp (mt hdiv.mpr h)
  have hex := lt_of_not_ge hi
  have hpd : p i ∣ D := by
    rw [he]
    apply dvd_mul_of_dvd_right
    exact (dvd_pow_self _ (Nat.ne_of_gt (Nat.zero_lt_of_lt hex))).trans
      (Finset.dvd_prod_of_mem (fun j => p j ^ e j) (Finset.mem_univ i))
  have hs := primitive_factor_support (hp i) hpd hprim
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (quotient_prime_obstruction g hg hind χ hχ hinj S hS p hp hd a u C ha hu f e i hs hex)
  refine ⟨M,fun m hm ht => lt_of_not_ge fun hge => ?_⟩
  rw [hf,he] at ht
  rw [he] at hm
  exact hM m hge hm ht

theorem hadamard_content_bound [NormalizedGCDMonoid (Polynomial K)]
    (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (S : Set (FinPlace K)) (hS : S.Finite) (F G : R) (hG : G ≠ 0) :
    (∃ H : R, single (1 : Λ) (coefficientContent G) * F = G * H) ∨
      ∃ M : ℕ, ∀ m : ℕ, recurrenceEval χ m G ≠ 0 →
        recurrenceEval χ m F / recurrenceEval χ m G ∈ S.integer K → m < M := by
  obtain ⟨D,he,hprim⟩ := primitive_part hG
  by_cases h : D ∣ F
  · obtain ⟨H,hH⟩ := h
    exact Or.inl ⟨H,by rw [hH, ← mul_assoc, ← he]⟩
  right
  have hD : D ≠ 0 := fun h => hG (by rw [he,h,mul_zero])
  simpa only [← he] using quotient_nondivision_bound g hg hind χ hχ hinj S hS F D
    (single 1 (coefficientContent G)) hD hprim h

end Q474.Arithmetic
