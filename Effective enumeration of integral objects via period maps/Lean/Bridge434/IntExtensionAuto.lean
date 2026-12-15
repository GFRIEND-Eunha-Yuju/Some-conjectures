import IntAutEnum
import IntFilterAut

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField Bridge434.Inertia

namespace Q478.External

set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 1400

theorem can_int_extension_auto :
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
      ALL (k : List K) (_ : IntermediateField.adjoin ℚ {x | x ∈ k} = ⊤),
      getE (k.map (algebraMap K E)) ⟶ₑ INPUT b : List E,
      ALL (_ : IntermediateField.adjoin K {x | x ∈ b} = L),
      getE (∃ (q : Ideal (𝓞 L)) (_ : q.IsPrime), q.LiesOver p ∧
        q.ramificationIdx (𝓞 K) = 1 ∧
        ∃! ψ : A →+* (localAlgebra (F := L) ℤ q), ∀ z, (ψ z : L) = φ z)) := by
  eff_intro K _ _ E _ _ _ L p _ hp l hl hm h A R _ _ _ _ base φ S hS hx k hk hk' b hb
  eff_obtain n g hg (ha) := can_int_aut_enum K E k hk
  · eff
  · eff
  eff_obtain m τ hτ (ht) := can_int_filter_aut K E L b hb n g hg
  · eff
  · eff
  · eff
  eff_apply can_int_extension_from_generators K E L p hp l hl A R base φ S hS m τ hτ
  all_goals eff

#print axioms can_int_extension_auto

end Q478.External
