import CrossLaws
import GenericDescent
import OutputQuotient

/-!
# Eligible classes in the étale groupoid presentation (Definition 1.1)

The class spaces, restriction and its essential image are defined before any
arithmetic or algorithm is introduced. The object over the field may use an
arbitrary surjective étale cover of the field. Only its isomorphism class has
to come from the integral base.
-/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 2500
set_option backward.isDefEq.respectTransparency false

namespace Descent
variable {S T : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]

def isoSetoid (D : Atlas S) [GroupoidLaws D] : Setoid (Descent D) where
  r X Y := Nonempty (CrossIso X.datum Y.datum)
  iseqv := {
    refl := fun X => ⟨CrossIso.refl X.datum⟩
    symm := fun ⟨r⟩ => ⟨r.symm⟩
    trans := fun ⟨r⟩ ⟨s⟩ => ⟨r.trans s⟩ }

abbrev Classes (D : Atlas S) [GroupoidLaws D] := Quotient (isoSetoid D)

def cls (X : Descent D) : Classes D := Quotient.mk (isoSetoid D) X

theorem cls_eq (X Y : Descent D) : X.cls = Y.cls ↔ Nonempty (CrossIso X.datum Y.datum) :=
  by
    unfold cls
    constructor
    · exact Quotient.exact
    · intro h
      apply Quotient.sound
      exact h

variable (b : T ⟶ S)
def pull (X : Descent D) : Descent (D.baseChange b) :=
  ⟨pullback b X.p, pullback.fst b X.p, X.datum.baseChange b⟩

def restrict : Classes D → Classes (D.baseChange b) :=
  Quotient.lift (fun X => (X.pull b).cls) (by
    rintro X Y ⟨r⟩
    exact (cls_eq _ _).mpr ⟨r.baseChange b⟩)

@[simp] theorem restrict_cls (X : Descent D) : restrict b X.cls = (X.pull b).cls := rfl

theorem restrict_injective [QuasiCompact b] [QuasiSeparated b] (hb : IntegralLLP b) :
    Function.Injective (restrict (D := D) b) := by
  intro x y
  induction x using Quotient.inductionOn with | _ X =>
    induction y using Quotient.inductionOn with | _ Y =>
      change restrict b X.cls = restrict b Y.cls → X.cls = Y.cls
      rw [restrict_cls,restrict_cls,cls_eq,cls_eq]
      exact (integralDescentIsoEquiv hb X.datum Y.datum).nonempty_congr.mpr

/-- The essential image on isomorphism classes. -/
def eligible (D : Atlas S) [GroupoidLaws D] (b : T ⟶ S) : Set (Classes (D.baseChange b)) :=
  Set.range (restrict (D := D) b)

theorem eligible_iff (Y : Descent (D.baseChange b)) :
    Y.cls ∈ eligible D b ↔ ∃ X : Descent D, Nonempty (CrossIso (X.pull b).datum Y.datum) := by
  constructor
  · rintro ⟨x,h⟩
    induction x using Quotient.inductionOn with | _ X => exact ⟨X,(cls_eq _ _).mp h⟩
  · rintro ⟨X,h⟩
    exact ⟨X.cls, (cls_eq _ _).mpr h⟩

def eligibleEquiv [QuasiCompact b] [QuasiSeparated b] (hb : IntegralLLP b) :
    Classes D ≃ ↥(eligible D b) := Equiv.ofInjective _ (restrict_injective b hb)

#print axioms isoSetoid
#print axioms restrict_injective
#print axioms eligible_iff
end Descent

open Descent
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  {m : ℕ} {L : Fin m → Batch D}

/-- The restriction to the generic point is fully faithful on isomorphisms. -/
def genericRestriction (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) :
    Classes D ≃ ↥(eligible D b) := by
  have hf := generic_open_properties (placeOpen K s) b hb
  letI := hf.2.1
  letI := hf.2.2
  exact eligibleEquiv b hf.1

omit [NumberField K] in
theorem same_iff_restrict (X Y : Descent D) : SameGeneric b X Y ↔
    restrict b X.cls = restrict b Y.cls := by
  rw [restrict_cls, restrict_cls, cls_eq]
  exact (genericDescentIsoEquiv b X.datum Y.datum).nonempty_congr.symm

namespace GenericExact
omit [NumberField K]
variable (h : GenericExact b L)

/-- Canonical map to actual generic classes, with codomain independent of `L`. -/
def toEligible : Quotient h.classes → ↥(eligible D b) :=
  Quotient.lift (fun X => ⟨restrict b X.cls, X.cls, rfl⟩) (by
    intro X Y e
    exact Subtype.ext ((same_iff_restrict X Y).mp e))

theorem toEligible_bijective : Function.Bijective h.toEligible := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ X =>
      induction y using Quotient.inductionOn with | _ Y =>
        intro he
        exact Quotient.sound ((same_iff_restrict X Y).mpr (congrArg Subtype.val he))
  · rintro ⟨y,x,rfl⟩
    induction x using Quotient.inductionOn with | _ X => exact ⟨Quotient.mk h.classes X,rfl⟩

def eligibleRows : ↥(eligible D b) ≃ Row L :=
  (Equiv.ofBijective h.toEligible h.toEligible_bijective).symm.trans h.rowsEquiv

theorem eligibleRows_spec (X : Descent D) (r : Row L) :
    h.eligibleRows ⟨restrict b X.cls,X.cls,rfl⟩ = r ↔ Represents L b X r := by
  let e := Equiv.ofBijective h.toEligible h.toEligible_bijective
  change h.rowsEquiv (e.symm (e (Quotient.mk h.classes X))) = r ↔ _
  rw [Equiv.symm_apply_apply]
  change h.index X = r ↔ _
  exact ⟨fun hr => hr ▸ h.index_spec X, fun hr => (h.1 X).unique (h.index_spec X) hr⟩

include h in
theorem finite_eligible : Finite ↥(eligible D b) := Finite.of_equiv _ h.eligibleRows.symm

include h in
theorem count_eligible : Nat.card ↥(eligible D b) = ∑ i, (L i).t := by
  rw [Nat.card_congr h.eligibleRows,Nat.card_eq_fintype_card]
  simp [Row,Fintype.card_sigma]

#print axioms eligibleRows
#print axioms eligibleRows_spec
#print axioms count_eligible
end GenericExact
end
end Positive.Output
