import GeometricEnumeration
import MixedSections
import StackEquivalence

/-! # Enumeration and étale descent on every surjective étale cover

The same finite output works simultaneously over arbitrarily chosen covers.
Only the finite presentation is read. `MixedStep` is an additional geometric
hypothesis in the positive-dimensional branch of the decision procedure.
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
  {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  {m : ℕ} {L : Fin m → Batch D}


/-- The comparison functor is inverted by gluing the supplied cover data. -/
def coverGenericEquivalence (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)
    {X : Scheme.{0}} (f : X ⟶ (placeOpen K s).toScheme) [Etale f] [Surjective f] :
    CoverData D f ≌ (restrictionFunctor (D := D) b).EssImageSubcategory :=
  (stackEquivalence D f).symm.trans (integralEquivalence hb)

/-- The row of a local presentation with descent datum is computed on its
explicit gluing. This condition is independent of the chosen cover. -/
def AllCoverRows (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (L : Fin m → Batch D) : Prop :=
  ∀ {X : Scheme.{0}} (f : X ⟶ (placeOpen K s).toScheme) [Etale f] [Surjective f],
    (∃ e : Skeleton (CoverData D f) ≃ Row L, ∀ P r,
      e (toSkeleton P) = r ↔ Represents L b ((gluingFunctor D f).obj P) r) ∧
    Finite (Skeleton (CoverData D f)) ∧ Nat.card (Skeleton (CoverData D f)) = ∑ i, (L i).t

omit [NumberField K] in
theorem CategoricalRows.coverRows (hc : CategoricalRows b L) : AllCoverRows b L := by
  intro X f hf hs
  obtain ⟨e, he⟩ := hc.2.2.2.1
  let A := (stackEquivalence D f).symm
  let F := A.functor
  let i := Equiv.ofBijective F.mapSkeleton.obj
    ⟨F.mapSkeleton_injective, F.mapSkeleton_surjective⟩
  let j := i.trans e
  refine ⟨⟨j, fun P r => ?_⟩, Finite.of_equiv _ j.symm, ?_⟩
  · change e (F.mapSkeleton.obj (toSkeleton P)) = r ↔ _
    rw [Functor.mapSkeleton_obj_toSkeleton]
    exact he _ _
  · rw [Nat.card_congr j, Nat.card_eq_fintype_card]
    simp [Row, Fintype.card_sigma]
end

/-- Enumeration with no dependence of the algorithm on covers, sections,
monodromy labels, or intersection multiplicities. The geometric hypothesis
is used in the proof of termination and completeness. -/
theorem can_enumerate_mixed_groupoid :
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
      ALL (_ : Modification.CoversCurves T ∨ MixedStep D),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) b z ∧ (∀ i, Batch.Correct b (z (g i).val) (L i)) ∧
            CategoricalRows b L ∧ AllCoverRows b L ∧ Finite (Skeleton (Descent D)) ∧
            Finite (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory) ∧
            Nat.card (Skeleton (Descent D)) = ∑ i, (L i).t ∧
            Nat.card (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory) = ∑ i, (L i).t)
          (getE (Nat.card (Skeleton (Descent D))) ∧ₑ
            getE (Nat.card (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory)) ∧ₑ
            getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
            getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := can_enumerate_generic
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb v p q hv hp hq r Q he hQ progress
  have hc := algebraic_input T Q ((input_iff_without_zero T).mpr (progress.imp_right selected_of_mixed))
  eff_obtain a z m g L h (out) := run K s d w k D U A B T b hi hb (nonempty_places b)
    v p q hv hp hq r Q he (Or.inl hc)
  all_goals try eff
  have hcat := h.2.2.categorical hb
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
    eff
  exact ⟨h.1,h.2.1,hcat,hcat.coverRows,counts⟩

#print axioms coverGenericEquivalence
#print axioms CategoricalRows.coverRows
#print axioms can_enumerate_mixed_groupoid
end
end Positive.Output
