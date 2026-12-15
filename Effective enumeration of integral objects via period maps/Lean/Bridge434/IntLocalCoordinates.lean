import IntLocalFixed
import IntAtUnder
import ExtraFormsStabilizer
import ArrowPlace

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField

namespace Q478.External

set_option synthInstance.maxSize 1900
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois K E] (hi : ∀ x : K, (algebraMap K E x : ℂ) = (x : ℂ))
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)



theorem intLocalCoordinates {B : Type*} [MulAction Gal(E/K) B] (b : B)
    (hb : ∀ g : localInertia K ι, intLocalRestrict K E hi ι g • b = b)
    (x : List (IntermediateField.fixedField (MulAction.stabilizer Gal(E/K) b)))
    (hx : ∀ z ∈ x, ‖ι (inclQbar E (z : E))‖ ≤ 1) :
    let L := IntermediateField.fixedField (MulAction.stabilizer Gal(E/K) b)
    ∃ (q : Ideal (𝓞 L)) (_ : q.IsPrime),
      q.LiesOver (finPlace K ι).asIdeal ∧ q.ramificationIdx (𝓞 K) = 1 ∧
      ∀ z ∈ x, Bridge434.Inertia.integralAt q z := by
  intro L
  obtain ⟨q,hq,ho,he,rfl⟩ := intLocalFixed_place K E hi ι b hb
  refine ⟨_, hq, ho, he, ?_⟩
  intro z hz
  rw [int_at_under, abv_finPlace]
  exact hx z hz

#print axioms intLocalCoordinates
end Q478.External
