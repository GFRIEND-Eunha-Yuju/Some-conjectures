import SelectedStep
import CechOpenNonempty

/-! # Uniform enumeration with an intrinsic output type

Any map from the generic point ensures that the base open is nonempty.
The number of classes of integral objects follows from extension of generic
isomorphisms. All arithmetic inputs are inherited from the presentation.
-/
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output
open Descent
noncomputable section
set_option maxHeartbeats 15500000
set_option synthInstance.maxSize 4200
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

section
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}

omit [NumberField K] in
theorem nonempty_places (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme) :
    ∃ a ∈ s, a ≠ 0 := by
  let x : Spec (CommRingCat.of K) := (⟨⊥, inferInstance⟩ : PrimeSpectrum K)
  have hx : (b x).val ∉ PrimeSpectrum.zeroLocus {a : 𝓞 K | a ∈ s} := (b x).property
  rw [PrimeSpectrum.mem_zeroLocus] at hx
  by_contra! h
  apply hx
  intro a ha
  rw [h a ha]
  exact zero_mem _

variable {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)

/-- The geometric hypothesis is used as a proof, and has no input channel. -/
theorem algebraic_input [Algebra (𝓞 K) U] {r : ℕ}
    (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r))
    (h : Modification.CoversCurves T ∨ SelectedStep D ∨ Ring.KrullDimLE 0 (qbar ⊗[ℤ] U)) :
    CoversAlgebraic T := by
  rcases h with h | h | h
  · exact Modification.algebraic_of_curves T Q h
  · exact algebraic_of_complex T Q (complex_of_period T (period_of_normal (normal_of_selected h)))
  · exact of_finite T ((FiniteAtlas.iff_krullDimLE_zero_of_chart T).mpr h)

/-- The two class counts agree via restriction, even before constructing a list. -/
theorem same_count (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) :
    Nat.card (Classes D) = Nat.card ↥(eligible D b) :=
  Nat.card_congr (genericRestriction hb)

end

theorem can_enumerate_and_count :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT s : List (𝓞 K), INPUT d w k : ℕ,
      ALL (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
        (T : Chart D U A B d w k)
        (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
        (_ : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
        (_ : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K),
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code, INPUT q : Fin k → ZeroJoin.Code,
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      INPUT r : ℕ, ALL (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r)) (_ : Q.val = T.l),
      getE Q.relation ⟶ₑ
      ALL (_ : Modification.CoversCurves T ∨ SelectedStep D ∨ Ring.KrullDimLE 0 (qbar ⊗[ℤ] U)),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) b z ∧ (∀ i, Batch.Correct b (z (g i).val) (L i)) ∧
            CorrectRows b L ∧ Finite (Classes D) ∧ Nat.card (Classes D) = ∑ i, (L i).t)
          (getE (Nat.card (Classes D)) ∧ₑ getE (Nat.card ↥(eligible D b)) ∧ₑ getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ
            getE m ∧ₑ getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := can_enumerate_eligible
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb v p q hv hp hq r Q he hQ progress
  have hs := nonempty_places b
  have hc := algebraic_input T Q progress
  eff_obtain a z m g L h (out) := run K s d w k D U A B T b hi hb hs v p q hv hp hq r Q he (Or.inl hc)
  all_goals try eff
  eff_use a
  eff_use z
  eff_use m
  eff_use g
  eff_use L
  eff_split
  · eff_split
    · rw [same_count (D := D) hb]
      eff
    · eff_apply out
  obtain ⟨_,_,_,hf,heq⟩ := h.2.2
  have := hf
  exact ⟨h.1, h.2.1, h.2.2, Finite.of_equiv _ (genericRestriction hb).symm,
    (same_count hb).trans heq⟩

#print axioms nonempty_places
#print axioms algebraic_input
#print axioms same_count
#print axioms can_enumerate_and_count
end
end Positive.Output
