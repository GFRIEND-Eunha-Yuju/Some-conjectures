import IntAtUnder
import IntSearchOver

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField Bridge434.Inertia

namespace Q478.External

set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 1400

theorem can_int_extension :
    Can (ALL (K : Type) [Field K] [NumberField K]
      (E : IntermediateField ℚ ℂ) [NumberField E] [Algebra K E] [IsGalois K E]
      (L : IntermediateField K E) (p : Ideal (𝓞 K)) [p.IsMaximal] (_ : p ≠ ⊥)
      (l : List (𝓞 K)) (_ : Ideal.span {z | z ∈ l} = p),
      getE (l.map (algebraMap (𝓞 K) (𝓞 E))) ⟶ₑ nfData E ⟶ₑ
      INPUT d : ℕ, ALL (_ : 0 < d) (_ : (d : 𝓞 K) ∈ p)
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
  eff_intro K _ _ E _ _ _ L p _ hp l hl hm h d hd hdp A R _ _ _ _ base φ S hS hx n σ hσ hs
  rw [int_extension_iff L p hp base φ S hS]
  eff_apply can_int_search_over K E L p l hl d hd hdp
    (S.map (fun z => algebraMap L E (φ z))) n σ hσ
  all_goals eff

#print axioms can_int_extension

end Q478.External
