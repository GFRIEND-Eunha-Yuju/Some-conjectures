import OutputQuotient

/-!
# Effective counts from the returned batches

Only the number of batches and the per-index `Batch.Data` task are needed.
The chart, the batches themselves and the proof of exactness are hidden parameters.
-/
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External

namespace Positive.Output
noncomputable section

/-- Sum the actual numbers of twists in the batches, including empty batches. -/
theorem can_count_rows :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (s : List (𝓞 K)) (d w k : ℕ)
        (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
        (T : Chart D U A B d w k),
      INPUT m : ℕ, ALL L : Fin m → Batch D,
      (INPUT i, Batch.Data T (L i)) ⟶ₑ getE (∑ i, (L i).t)) := by
  eff_intro K _ s d w k D _ U A B _ _ _ _ T m L data
  eff_have sizes : getE (fun i => (L i).t)
  · eff_intro i
    eff_have batch := data i
    · eff
    unfold Batch.Data at batch
    eff
  eff

/-- With generic exactness, the same computation counts generic isomorphism classes. -/
theorem can_count_generic :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (s : List (𝓞 K)) (d w k : ℕ)
        (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
        (T : Chart D U A B d w k) (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme),
      INPUT m : ℕ, ALL (L : Fin m → Batch D) (h : GenericExact b L),
      (INPUT i, Batch.Data T (L i)) ⟶ₑ getE (Nat.card (Quotient h.classes))) := by
  eff_intro K _ s d w k D _ U A B _ _ _ _ T b m L h data
  rw [h.count]
  eff_apply can_count_rows K s d w k D U A B T m L <;> eff

#print axioms can_count_rows
#print axioms can_count_generic
end
end Positive.Output
