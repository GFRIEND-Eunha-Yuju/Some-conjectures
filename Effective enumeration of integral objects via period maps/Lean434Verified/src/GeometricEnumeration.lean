import DescentGroupoid
import PeriodSections
import ComplexDimension

/-! # A categorical output for the effective enumeration

The generic groupoid is formed on arbitrary surjective étale presentations.
The image below is Mathlib's full subcategory of the essential image, so its
skeleton counts generic isomorphism classes, with arbitrary stabilizers allowed.
The positive-dimensional geometric step remains an explicit hypothesis.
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

/-- Restriction to the generic point induces an equivalence onto its essential image. -/
def integralEquivalence (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) :
    Descent D ≌ (restrictionFunctor (D := D) b).EssImageSubcategory := by
  let f := genericRestrictionFullyFaithful (D := D) b hb
  letI := f.full
  letI := f.faithful
  exact (restrictionFunctor (D := D) b).toEssImage.asEquivalence

/-- The row is indexed by a representative of the given generic object up to
an actual isomorphism in the generic groupoid. -/
def Occurs (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (L : Fin m → Batch D) (Y : Descent (D.baseChange b)) (r : Row L) : Prop :=
  ∃ X : Descent D, Nonempty ((restrictionFunctor (D := D) b).obj X ≅ Y) ∧ Represents L b X r

omit [NumberField K] in
theorem occurs_iff (Y : Descent (D.baseChange b)) (r : Row L) :
    Occurs b L Y r ↔ Printed b L Y r := by
  exact exists_congr fun X => and_congr_left' (crossIsoEquivIso (X.pull b) Y).nonempty_congr.symm

/-- Incidence and uniqueness, for all generic presentations including those
with no integral model. The two equivalences also handle the empty output. -/
def CategoricalRows (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (L : Fin m → Batch D) : Prop :=
  (∀ Y : Descent (D.baseChange b), (restrictionFunctor (D := D) b).essImage Y ↔
    ∃! r : Row L, Occurs b L Y r) ∧
  (∀ r : Row L, ∃ Y, Occurs b L Y r) ∧
  (∀ Y Z r t, Occurs b L Y r → Occurs b L Z t → (Nonempty (Y ≅ Z) ↔ r = t)) ∧
  (∃ e : Skeleton (Descent D) ≃ Row L, ∀ X r, e (toSkeleton X) = r ↔ Represents L b X r) ∧
  (∃ e : Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory ≃ Row L,
    ∀ Y r, e (toSkeleton Y) = r ↔ Occurs b L Y.obj r)

/-- The integral class of each output row is independent of all choices. -/
def GenericExact.integralRows (h : GenericExact b L)
    (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) : Skeleton (Descent D) ≃ Row L :=
  (skeletonEquivClasses D).trans ((genericRestriction hb).trans h.eligibleRows)

theorem GenericExact.integralRows_spec (h : GenericExact b L)
    (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) (X : Descent D) (r : Row L) :
    h.integralRows hb (toSkeleton X) = r ↔ Represents L b X r := h.eligibleRows_spec X r

theorem GenericExact.categorical (h : GenericExact b L)
    (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) : CategoricalRows b L := by
  have hr := h.correctRows
  refine ⟨fun Y => ?_, fun r => ?_, fun Y Z r t hy hz => ?_,
    ⟨h.integralRows hb, h.integralRows_spec hb⟩, ?_⟩
  · simpa only [occurs_iff, eligible_iff_essImage] using hr.1 Y
  · simpa only [occurs_iff] using hr.2.1 r
  · exact (cls_eq_iff_nonempty_iso Y Z).symm.trans
      (hr.2.2.1 Y Z r t ((occurs_iff Y r).mp hy) ((occurs_iff Z t).mp hz))
  let F := restrictionFunctor (D := D) b
  let ff := genericRestrictionFullyFaithful (D := D) b hb
  let := ff.full
  let := ff.faithful
  let e : Skeleton (Descent D) ≃ Skeleton F.EssImageSubcategory :=
    Equiv.ofBijective F.toEssImage.mapSkeleton.obj
      ⟨F.toEssImage.mapSkeleton_injective, F.toEssImage.mapSkeleton_surjective⟩
  refine ⟨e.symm.trans (h.integralRows hb), ?_⟩
  intro Y r
  obtain ⟨X,⟨i⟩⟩ := Y.property
  have he : e (toSkeleton X) = toSkeleton Y := by
    change F.toEssImage.mapSkeleton.obj (toSkeleton X) = _
    rw [Functor.mapSkeleton_obj_toSkeleton]
    exact Quotient.sound ⟨F.essImage.isoMk i⟩
  rw [Equiv.trans_apply, ← he, Equiv.symm_apply_apply, h.integralRows_spec]
  constructor
  · exact fun hx => ⟨X,⟨i⟩,hx⟩
  · intro hy
    have hx : Printed b L Y.obj (h.index X) := (occurs_iff _ _).mp ⟨X,⟨i⟩,h.index_spec X⟩
    have eq := (h.printed_eq hx ((occurs_iff _ _).mp hy)).mp rfl
    exact eq ▸ h.index_spec X

omit [NumberField K] in
theorem CategoricalRows.counts (h : CategoricalRows b L) :
    Finite (Skeleton (Descent D)) ∧
    Finite (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory) ∧
    Nat.card (Skeleton (Descent D)) = ∑ i, (L i).t ∧
    Nat.card (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory) = ∑ i, (L i).t := by
  obtain ⟨_,_,_,⟨e,_⟩,⟨f,_⟩⟩ := h
  refine ⟨Finite.of_equiv _ e.symm, Finite.of_equiv _ f.symm, ?_, ?_⟩
  · rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    simp [Row, Fintype.card_sigma]
  · rw [Nat.card_congr f, Nat.card_eq_fintype_card]
    simp [Row, Fintype.card_sigma]
end

/-- The section and transverse-germ condition is required only in positive
dimension. No sections, comparison maps, covers or bounds are algorithm input. -/
theorem can_enumerate_groupoid :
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
      ALL (_ : Modification.CoversCurves T ∨ SectionStep D),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) b z ∧ (∀ i, Batch.Correct b (z (g i).val) (L i)) ∧
            CategoricalRows b L ∧ Finite (Skeleton (Descent D)) ∧
            Finite (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory) ∧
            Nat.card (Skeleton (Descent D)) = ∑ i, (L i).t ∧
            Nat.card (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory) = ∑ i, (L i).t)
          (getE (Nat.card (Skeleton (Descent D))) ∧ₑ
            getE (Nat.card (Skeleton (restrictionFunctor (D := D) b).EssImageSubcategory)) ∧ₑ
            getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
            getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := can_enumerate_generic
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb v p q hv hp hq r Q he hQ progress
  have hc := algebraic_input T Q ((input_iff_without_zero T).mpr (progress.imp_right selected_of_sections))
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
  exact ⟨h.1,h.2.1,hcat,counts⟩

#print axioms integralEquivalence
#print axioms GenericExact.categorical
#print axioms CategoricalRows.counts
#print axioms can_enumerate_groupoid
end
end Positive.Output
