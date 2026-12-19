import IntModulus
import IntExtension

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField Bridge434.Inertia

namespace Q478.External

set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 1400

theorem can_int_extension_from_generators :
    Can (ALL (K : Type) [Field K] [NumberField K]
      (E : IntermediateField ℚ ℂ) [NumberField E] [Algebra K E] [IsGalois K E]
      (L : IntermediateField K E) (p : Ideal (𝓞 K)) [p.IsMaximal] (_ : p ≠ ⊥)
      (l : List (𝓞 K)) (_ : Ideal.span {z | z ∈ l} = p),
      getE (l.map (algebraMap (𝓞 K) (𝓞 E))) ⟶ₑ nfData E ⟶ₑ
      ALL
      (A R : Type) [CommRing A] [CommRing R] [Algebra R A] [Algebra R L]
      (_ : ∀ q : Ideal (𝓞 L), q.IsPrime → q.LiesOver p → ∀ r : R,
        integralAt q (algebraMap R L r))
      (φ : A →ₐ[R] L) (S : List A) (_ : Algebra.adjoin R {z | z ∈ S} = ⊤),
      getE (S.map (fun z => algebraMap L E (φ z))) ⟶ₑ
      INPUT n : ℕ, ALL (σ : Fin n → Gal(E/K))
        (_ : ∀ g : Gal(E/K), g ∉ L.fixingSubgroup ↔ ∃ i, σ i = g),
      getE (fun i => ⇑(σ i)) ⟶ₑ
      getE (∃ (q : Ideal (𝓞 L)) (_ : q.IsPrime), q.LiesOver p ∧
        q.ramificationIdx (𝓞 K) = 1 ∧
        ∃! ψ : A →+* (localAlgebra (F := L) ℤ q), ∀ z, (ψ z : L) = φ z)) := by
  eff_intro K _ _ E _ _ _ L p _ hp l hl hm h A R _ _ _ _ base φ S hS hx n σ hσ hs
  eff_obtain d hd := can_int_modulus K E p hp l hl
  · eff
  eff_apply can_int_extension K E L p hp l hl d hd.1 hd.2 A R base φ S hS n σ hσ
  all_goals eff

#print axioms can_int_extension_from_generators

end Q478.External
