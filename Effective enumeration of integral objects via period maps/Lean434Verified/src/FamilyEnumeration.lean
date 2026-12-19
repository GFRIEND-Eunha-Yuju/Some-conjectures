import CoverFamilies

/-!
# One generic enumeration for all small étale covering families

The computed batches determine a unique natural numbering of the classes of
family descent data by the incidence rule on glued objects. The same row test
compares an arbitrary generic presentation with a family presentation. The
number of classes on any family is computed without an encoding of the family.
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
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  {m : ℕ} {L : Fin m → Batch D}

namespace CoverFamilies

/-- Numberings that commute with every geometric refinement. -/
abbrev RowIso (L : Fin m → Batch D) :=
  classes D ≅ (Functor.const (Family (placeOpen K s).toScheme)ᵒᵖ).obj (ULift.{1} (Row L))

def label (e : RowIso L) {U : Family (placeOpen K s).toScheme}
    (P : CoverData D (total U)) : Row L :=
  (e.hom.app (Opposite.op U) (toSkeleton P)).down

/-- Each row can be interpreted using the integral gluing, the generic restriction,
or the actual pullbacks to a common refinement. -/
structure RowCertificate (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (e : RowIso L) : Prop where
  incidence : ∀ (U : Family (placeOpen K s).toScheme) (P : CoverData D (total U)) r,
    label e P = r ↔ Represents L b ((gluingFunctor D (total U)).obj P) r
  generic : ∀ (U : Family (placeOpen K s).toScheme) (P : CoverData D (total U))
    (Y : Descent (D.baseChange b)) r, Occurs b L Y r →
      (label e P = r ↔ Nonempty ((restrictionFunctor (D := D) b).obj
        ((gluingFunctor D (total U)).obj P) ≅ Y))
  refinement : ∀ (U V W : Family (placeOpen K s).toScheme) (p : W ⟶ U) (q : W ⟶ V)
    (P : CoverData D (total U)) (Q : CoverData D (total V)),
    label e P = label e Q ↔ Nonempty ((pull D p).obj P ≅ (pull D q).obj Q)
  count : ∀ U : Family (placeOpen K s).toScheme, Finite (Skeleton (CoverData D (total U))) ∧
    Nat.card (Skeleton (CoverData D (total U))) = ∑ i, (L i).t

/-- The incidence rule alone determines both directions of the natural isomorphism. -/
theorem eq_of_incidence {e e' : RowIso L}
    (he : ∀ (U : Family (placeOpen K s).toScheme) (P : CoverData D (total U)) r,
      label e P = r ↔ Represents L b ((gluingFunctor D (total U)).obj P) r)
    (he' : ∀ (U : Family (placeOpen K s).toScheme) (P : CoverData D (total U)) r,
      label e' P = r ↔ Represents L b ((gluingFunctor D (total U)).obj P) r) : e = e' := by
  apply Iso.ext
  apply NatTrans.ext
  funext U
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  change Skeleton (CoverData D (total U.unop)) at x
  rw [← toSkeleton_fromSkeleton_obj x]
  let P := (fromSkeleton (CoverData D (total U.unop))).obj x
  have h : label e P = label e' P := (he _ P _).mpr ((he' _ P _).mp rfl)
  exact congrArg ULift.up.{1} h

end CoverFamilies

/-- A single, uniquely specified natural isomorphism for the entire output. -/
def AllFamilyRows (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (L : Fin m → Batch D) : Prop :=
  ∃! e : CoverFamilies.RowIso L, CoverFamilies.RowCertificate b e

namespace CoverFamilies

theorem familyRows_of_complete [NumberField K] {a : ℕ}
    {z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U)}
    (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z))
    (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)
    (hz : Complete (D := D) b z) (hL : ∀ i, Batch.Correct b (z (g i).val) (L i)) :
    AllFamilyRows b L := by
  have hc := ((exact_of_complete g hb hz hL).generic hb).categorical hb
  have h : RowCertificate b (rowIso g hb hz hL) := by
    refine ⟨fun _ P r ↦ rows_spec g hb hz hL P r, ?_,
      fun _ _ _ p q P Q ↦ same_row_iff g hb hz hL p q P Q,
      fun U ↦ (hc.coverRows (total U)).2⟩
    intro U P Y r hy
    let X := (gluingFunctor D (total U)).obj P
    have hx : Occurs b L ((restrictionFunctor (D := D) b).obj X)
        (label (rowIso g hb hz hL) P) := ⟨X, ⟨Iso.refl _⟩, (rows_spec g hb hz hL P _).mp rfl⟩
    exact (hc.2.2.1 _ _ _ _ hx hy).symm
  exact ⟨_, h, fun _ he ↦ eq_of_incidence he.incidence h.incidence⟩

/-- For unrelated families the isomorphism test at the generic point is equivalent
 to an isomorphism over the family of all pairwise intersections. -/
theorem generic_inter_iff (h : AllFamilyRows b L) {U V : Family (placeOpen K s).toScheme}
    (P : CoverData D (total U)) (Q : CoverData D (total V)) :
    Nonempty ((restrictionFunctor (D := D) b).obj ((gluingFunctor D (total U)).obj P) ≅
      (restrictionFunctor (D := D) b).obj ((gluingFunctor D (total V)).obj Q)) ↔
    Nonempty ((pull D (left U V)).obj P ≅ (pull D (right U V)).obj Q) := by
  obtain ⟨e, he, _⟩ := h
  let X := (gluingFunctor D (total V)).obj Q
  have hx : Occurs b L ((restrictionFunctor (D := D) b).obj X) (label e Q) :=
    ⟨X, ⟨Iso.refl _⟩, (he.incidence V Q _).mp rfl⟩
  exact (he.generic U P _ _ hx).symm.trans
    (he.refinement U V _ (left U V) (right U V) P Q)

end CoverFamilies
end

/-- The algebraic covering condition is proof-only. One run supplies all generic
rows and simultaneously counts the classes for every small étale family. -/
theorem can_enumerate_families :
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
      ALL (_ : CoversAlgebraic T),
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
    v p q hv hp hq r Q he (Or.inl progress)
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

#print axioms CoverFamilies.eq_of_incidence
#print axioms CoverFamilies.familyRows_of_complete
#print axioms CoverFamilies.generic_inter_iff
#print axioms can_enumerate_families
end
end Positive.Output
