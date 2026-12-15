import IntLocalRange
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


theorem intLocalFixed_iff {B : Type*} [MulAction Gal(E/K) B] (b : B) :
    ((finPlace E ι).asIdeal.under
      (𝓞 (IntermediateField.fixedField (MulAction.stabilizer Gal(E/K) b)))).ramificationIdx
        (𝓞 K) = 1 ↔ ∀ g : localInertia K ι, intLocalRestrict K E hi ι g • b = b := by
  rw [Bridge434.Inertia.under_ramification_one_iff _ _ (finPlace E ι).ne_bot,
    ← intLocalRestrict_range K E hi ι, IntermediateField.fixingSubgroup_fixedField]
  constructor
  · exact fun h g => h ⟨g,rfl⟩
  · rintro h _ ⟨g,rfl⟩
    exact h g

theorem intLocalFixed_place {B : Type*} [MulAction Gal(E/K) B] (b : B)
    (hb : ∀ g : localInertia K ι, intLocalRestrict K E hi ι g • b = b) :
    let L := IntermediateField.fixedField (MulAction.stabilizer Gal(E/K) b)
    ∃ (q : Ideal (𝓞 L)) (_ : q.IsPrime),
      q.LiesOver (finPlace K ι).asIdeal ∧ q.ramificationIdx (𝓞 K) = 1 ∧
      q = (finPlace E ι).asIdeal.under (𝓞 L) := by
  intro L
  refine ⟨(finPlace E ι).asIdeal.under (𝓞 L), inferInstance, ?_, (intLocalFixed_iff K E hi ι b).mpr hb, rfl⟩
  rw [← int_local_comap K E hi ι]
  exact ⟨by rw [Ideal.under_under] <;> rfl⟩

#print axioms intLocalFixed_iff
#print axioms intLocalFixed_place
end Q478.External

