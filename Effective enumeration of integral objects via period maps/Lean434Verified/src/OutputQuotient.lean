import BatchClassification
import GenericIsomorphism

/-!
# The generic isomorphism classes of extendible presentations

The quotient is taken over the generic point. The printed rows contain exactly
one representative for each class. Their number is the sum of the batch sizes.
-/
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 3500
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  {m : ℕ} {L : Fin m → Batch D}

def SameGeneric (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (X Y : Descent D) : Prop := Nonempty (RelativeIso b X.datum Y.datum)

omit [GroupoidLaws D] in
theorem generic_iff (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) (X Y : Descent D) :
    SameGeneric b X Y ↔ Nonempty (CrossIso X.datum Y.datum) := by
  obtain ⟨hf,hq,hs⟩ := generic_open_properties (placeOpen K s) b hb
  exact (genericIsoEquiv hf X.datum Y.datum).symm.nonempty_congr

/-- This is the class-level output specification. It does not require a choice of
representative of any input presentation. -/
def GenericExact (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (L : Fin m → Batch D) : Prop :=
  (∀ X : Descent D, ∃! r : Row L, Represents L b X r) ∧
  (∀ r : Row L, ∃ X : Descent D, Represents L b X r) ∧
  ∀ X Y : Descent D, ∀ r t : Row L, Represents L b X r → Represents L b Y t →
    (SameGeneric b X Y ↔ r = t)

theorem Exact.generic (h : Exact b L) (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) :
    GenericExact b L :=
  ⟨h.1,h.2.1,fun X Y r t hr ht => (generic_iff hb X Y).trans (h.2.2 X Y r t hr ht)⟩

namespace GenericExact
omit [NumberField K]
variable (h : GenericExact b L)

def index (X : Descent D) : Row L := (h.1 X).exists.choose

theorem index_spec (X : Descent D) : Represents L b X (h.index X) := (h.1 X).exists.choose_spec

theorem index_surjective : Function.Surjective h.index := by
  intro r
  obtain ⟨X,hX⟩ := h.2.1 r
  exact ⟨X, (h.1 X).unique (h.index_spec X) hX⟩

theorem iff_index (X Y : Descent D) : SameGeneric b X Y ↔ h.index X = h.index Y :=
  h.2.2 X Y _ _ (h.index_spec X) (h.index_spec Y)

include h in
theorem equivalence : Equivalence (SameGeneric (D := D) b) where
  refl X := (h.iff_index X X).mpr rfl
  symm {X Y} h₁ := (h.iff_index Y X).mpr ((h.iff_index X Y).mp h₁).symm
  trans {X Y Z} h₁ h₂ := (h.iff_index X Z).mpr
    (((h.iff_index X Y).mp h₁).trans ((h.iff_index Y Z).mp h₂))

def classes : Setoid (Descent D) := ⟨SameGeneric b, h.equivalence⟩

def rowOfClass : Quotient h.classes → Row L :=
  Quotient.lift h.index (fun X Y hXY => (h.iff_index X Y).mp hXY)

theorem rowOfClass_bijective : Function.Bijective h.rowOfClass := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ X =>
      induction y using Quotient.inductionOn with | _ Y =>
        intro he
        exact Quotient.sound ((h.iff_index X Y).mpr he)
  · intro r
    obtain ⟨X,hX⟩ := h.index_surjective r
    exact ⟨Quotient.mk h.classes X,hX⟩

def rowsEquiv : Quotient h.classes ≃ Row L := Equiv.ofBijective _ h.rowOfClass_bijective

theorem finite_classes : Finite (Quotient h.classes) := Finite.of_equiv _ h.rowsEquiv.symm

theorem count : Nat.card (Quotient h.classes) = ∑ i, (L i).t := by
  rw [Nat.card_congr h.rowsEquiv, Nat.card_eq_fintype_card]
  simp [Row,Fintype.card_sigma]

#print axioms rowsEquiv
#print axioms count
end GenericExact
end
end Positive.Output
