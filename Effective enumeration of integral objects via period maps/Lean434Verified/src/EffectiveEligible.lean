import Eligible
import BatchEnumeration
import BatchCount

/-!
# A single uniform computation of representatives and cardinality

The input codes are those of `can_algebraic_enumeration`. The result also
returns the cardinality of the essential image of restriction. The proof relates
any representative on any cover of the field to the actual row of the output.
-/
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
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  {m : ℕ} {L : Fin m → Batch D}

def Printed (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (L : Fin m → Batch D) (Y : Descent (D.baseChange b)) (r : Row L) : Prop :=
  ∃ X : Descent D, Nonempty (CrossIso (X.pull b).datum Y.datum) ∧ Represents L b X r

/-- Every generic presentation is tested up to isomorphism. -/
def CorrectRows (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (L : Fin m → Batch D) : Prop :=
  (∀ Y : Descent (D.baseChange b), Y.cls ∈ eligible D b ↔ ∃! r : Row L, Printed b L Y r) ∧
  (∀ r : Row L, ∃ Y, Printed b L Y r) ∧
  (∀ Y Z r t, Printed b L Y r → Printed b L Z t → (Y.cls = Z.cls ↔ r = t)) ∧
  Finite ↥(eligible D b) ∧ Nat.card ↥(eligible D b) = ∑ i, (L i).t

namespace GenericExact
variable (h : GenericExact b L)
include h

theorem printed_eq {Y Z : Descent (D.baseChange b)} {r t : Row L}
    (hr : Printed b L Y r) (ht : Printed b L Z t) : Y.cls = Z.cls ↔ r = t := by
  obtain ⟨X,e,hX⟩ := hr
  obtain ⟨X',e',hX'⟩ := ht
  rw [← (cls_eq _ _).mpr e, ← (cls_eq _ _).mpr e']
  exact (same_iff_restrict X X').symm.trans (h.2.2 X X' _ _ hX hX')

theorem correctRows : CorrectRows b L := by
  refine ⟨fun Y => ?_, fun r => ?_, fun _ _ _ _ => h.printed_eq, h.finite_eligible, h.count_eligible⟩
  · rw [eligible_iff]
    constructor
    · rintro ⟨X,e⟩
      have p : Printed b L Y (h.index X) := ⟨X,e,h.index_spec X⟩
      exact ⟨_,p,fun _ hp => (h.printed_eq hp p).mp rfl⟩
    · rintro ⟨r,⟨X,e,_⟩,_⟩
      exact ⟨X,e⟩
  · obtain ⟨X,hX⟩ := h.2.1 r
    exact ⟨X.pull b,X,⟨CrossIso.refl _⟩,hX⟩
end GenericExact
end

theorem can_enumerate_eligible :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT s : List (𝓞 K), INPUT d w k : ℕ,
      ALL (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
        (T : Chart D U A B d w k)
        (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
        (_ : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
        (_ : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) (_ : ∃ a ∈ s, a ≠ 0),
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code, INPUT q : Fin k → ZeroJoin.Code,
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      INPUT r : ℕ, ALL (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r)) (_ : Q.val = T.l),
      getE Q.relation ⟶ₑ
      ALL (_ : CoversAlgebraic T ∨ WordStep D ∨ FiniteAtlas U),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) b z ∧ (∀ i, Batch.Correct b (z (g i).val) (L i)) ∧
            CorrectRows b L)
          (getE (Nat.card ↥(eligible D b)) ∧ₑ getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ
            getE m ∧ₑ getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := can_enumerate_generic
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb hs v p q hv hp hq r Q he hQ progress
  eff_obtain a z m g L h (hc) := run K s d w k D U A B T b hi hb hs v p q hv hp hq r Q he progress
  all_goals try eff
  eff_use a
  eff_use z
  eff_use m
  eff_use g
  eff_use L
  eff_split
  · eff_split
    · rw [h.2.2.count_eligible]
      eff_apply can_count_rows K s d w k D U A B T m L <;> eff
    · eff_apply hc
  exact ⟨h.1,h.2.1,h.2.2.correctRows⟩

#print axioms GenericExact.correctRows
#print axioms can_enumerate_eligible
end
end Positive.Output
