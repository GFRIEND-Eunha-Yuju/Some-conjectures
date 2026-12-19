import IntBaseGenerators
import IntBadPlaces

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField Bridge434.Inertia

namespace Q478.External

set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 350000

theorem can_int_bad_input :
    Can (ALL (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E]
      [Algebra K E] [IsGalois K E], nfData K ⟶ₑ nfData E ⟶ₑ
      ALL (_ : ∀ x : K, (algebraMap K E x : ℂ) = (x : ℂ)), INPUT d : ℕ, ALL (_ : 0 < d), INPUT s : List (𝓞 K),
      INPUT m : ℕ, ALL (L : Fin m → IntermediateField K E), INPUT b : Fin m → List E,
      ALL (_ : ∀ j, IntermediateField.adjoin K {x | x ∈ b j} = L j)
        (A : Fin m → Type) (R : Type) [∀ j, CommRing (A j)] [CommRing R]
        [∀ j, Algebra R (A j)] [∀ j, Algebra R (L j)]
        (_ : ∀ v : FinPlace K, (d : 𝓞 K) ∈ v.asIdeal → (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
          ∀ j, ∀ q : Ideal (𝓞 (L j)), q.IsPrime → q.LiesOver v.asIdeal →
          ∀ r : R, integralAt q (algebraMap R (L j) r))
        (φ : ∀ j, A j →ₐ[R] (L j)) (S : ∀ j, List (A j))
        (_ : ∀ j, Algebra.adjoin R {z | z ∈ S j} = ⊤),
      getE (fun j => (S j).map (fun z => algebraMap (L j) E (φ j z))) ⟶ₑ
      getE (∀ v : FinPlace K, (d : 𝓞 K) ∈ v.asIdeal → (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
        ∃ j : Fin m, ∃ (q : Ideal (𝓞 (L j))) (_ : q.IsPrime),
          q.LiesOver v.asIdeal ∧ q.ramificationIdx (𝓞 K) = 1 ∧
          ∃! ψ : A j →+* (localAlgebra (F := L j) ℤ q),
            ∀ z, (ψ z : L j) = φ j z)) := by
  eff_intro K E _ _ _ _ hK hE hi d hd s m L b hb A R _ _ _ _ base φ S hS hx
  eff_have hι : getE (⇑(algebraMap K E))
  · eff_intro x
    eff_change exactC (algebraMap K E x)
    rw [hi]
    eff
  eff_obtain k hk := can_int_base_generators K
  · eff
  eff_apply can_int_bad_places K E k hk d hd s m L b hb A R base φ S hS
  all_goals eff

#print axioms can_int_bad_input

end Q478.External

