import IntMarked
import IntExtensionAuto

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField Bridge434.Inertia

namespace Q478.External

set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 350000

theorem can_int_bad_places :
    Can (ALL (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E]
      [Algebra K E] [IsGalois K E], nfData K ⟶ₑ nfData E ⟶ₑ
      getE (⇑(algebraMap K E)) ⟶ₑ
      ALL (k : List K) (_ : IntermediateField.adjoin ℚ {x | x ∈ k} = ⊤),
      getE k ⟶ₑ INPUT d : ℕ, ALL (_ : 0 < d), INPUT s : List (𝓞 K),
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
  eff_intro K E _ _ _ _ hK hE hι k hk hk' d hd s m L b hb A R _ _ _ _ base φ S hS hx
  eff_have hi : getE (⇑(algebraMap (𝓞 K) (𝓞 E)))
  · eff_intro x
    eff_change getE (algebraMap K E (x : K))
    eff
  eff_apply can_int_all_marked K d hd s (fun v =>
    ∃ j : Fin m, ∃ (q : Ideal (𝓞 (L j))) (_ : q.IsPrime),
      q.LiesOver v.asIdeal ∧ q.ramificationIdx (𝓞 K) = 1 ∧
      ∃! ψ : A j →+* (localAlgebra (F := L j) ℤ q), ∀ z, (ψ z : L j) = φ j z)
  · eff
  · eff
  · eff
  · eff_intro v hv hs l hl
    eff_have ht : getE (fun j : Fin m =>
        ∃ (q : Ideal (𝓞 (L j))) (_ : q.IsPrime),
          q.LiesOver v.asIdeal ∧ q.ramificationIdx (𝓞 K) = 1 ∧
          ∃! ψ : A j →+* (localAlgebra (F := L j) ℤ q), ∀ z, (ψ z : L j) = φ j z)
    · eff_intro j
      eff_apply can_int_extension_auto K E (L j) v.asIdeal v.ne_bot l hl
        (A j) R (base v hv hs j) (φ j) (S j) (hS j) k hk (b j) (hb j)
      all_goals eff
    eff

#print axioms can_int_bad_places

end Q478.External

