import NormalToriStep
import FamilyEnumeration

/-! # Enumeration on all covers from data on the smooth interior

Proof-only hypotheses are quantified by `ALL`, distinct from the `INPUT`
codes. The compatible extension, big line and comparison conditions of
`Active.NormalToriStep` still have to be derived from local period maps.
-/
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output
open Descent
noncomputable section
set_option maxHeartbeats 15500000
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

section
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
  {d w k : ℕ} (T : Chart D U A B d w k)

theorem normal_tori_input {r : ℕ} (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r))
    (h : Modification.CoversCurves T ∨ Active.NormalToriStep D) : CoversAlgebraic T := by
  rcases h with h | h
  · exact Modification.algebraic_of_curves T Q h
  · exact algebraic_of_complex T Q (complex_of_period T
      (period_of_normal (Active.normal_of_normal_tori h)))
end

/-- The algebraic covering condition is proof-only. One run supplies all generic
rows and simultaneously counts the classes for every small étale family. -/
theorem can_enumerate_normal_tori :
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
      ALL (_ : Modification.CoversCurves T ∨ Active.NormalToriStep D),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) b z ∧ (∀ i, Batch.Correct b (z (g i).val) (L i)) ∧
            CategoricalRows b L ∧ AllCoverRows b L ∧ AllFamilyRows b L ∧
            Finite (Skeleton (Descent D)) ∧
            Finite (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory) ∧
            Nat.card (Skeleton (Descent D)) = ∑ i, (L i).t ∧
            Nat.card (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory) = ∑ i, (L i).t)
          ((ALL V : CoverFamilies.Family (placeOpen K s).toScheme,
              getE (Nat.card (Skeleton (CoverData D (CoverFamilies.total V))))) ∧ₑ
            getE (Nat.card (Skeleton (Descent D))) ∧ₑ
            getE (Nat.card (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory)) ∧ₑ
            getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
            getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := can_enumerate_generic
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb v p q hv hp hq r Q he hQ progress
  eff_obtain a z m g L h (out) := run K s d w k D U A B T b hi hb (nonempty_places b)
    v p q hv hp hq r Q he (Or.inl (normal_tori_input T Q progress))
  all_goals try eff
  have hcat := h.2.2.categorical hb
  have hfam := CoverFamilies.familyRows_of_complete g hb h.1 h.2.1
  have counts := hcat.counts
  eff_use a
  eff_use z
  eff_use m
  eff_use g
  eff_use L
  eff_split
  · rw [counts.2.2.1, counts.2.2.2]
    eff_have num : getE (∑ i, (L i).t)
    · eff_apply can_count_rows K s d w k D U A B T m L <;> eff
    eff_split
    · eff_intro V
      rw [(hfam.exists.choose_spec.count V).2]
      eff
    · eff
  exact ⟨h.1, h.2.1, hcat, hcat.coverRows, hfam, counts⟩

#print axioms normal_tori_input
#print axioms can_enumerate_normal_tori
end
end Positive.Output
