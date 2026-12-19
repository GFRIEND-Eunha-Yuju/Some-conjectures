import IntLocalRestrict
import InertiaCriterion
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


theorem intLocalRestrict_le :
    (intLocalRestrict K E hi ι).range ≤ (finPlace E ι).asIdeal.inertia Gal(E/K) := by
  rintro _ ⟨g,rfl⟩ x
  change _ ∈ (finPlace E ι).asIdeal
  rw [← FinPlace.abv_lt_one_iff, abv_finPlace]
  change ‖emb E ι (intLocalRestrict K E hi ι g (x : E) - (x : E))‖ < 1
  rw [map_sub, emb_apply, intLocalRestrict_apply, resQ_apply]
  apply (mem_inertia_iff_norm.mp g.property.1)
  change ‖emb E ι (x : E)‖ ≤ 1
  rw [← abv_finPlace]
  exact (finPlace E ι).abv_le_one x

include hi in
theorem int_local_comap : (finPlace E ι).comap (algebraMap K E) = finPlace K ι := by
  have h : K ≤ E := by
    intro x hx
    have he : (algebraMap K E ⟨x,hx⟩ : ℂ) = x := hi ⟨x,hx⟩
    rw [← he]
    exact (algebraMap K E ⟨x,hx⟩).property
  have he : algebraMap K E = (IntermediateField.inclusion h).toRingHom :=
    RingHom.ext fun x => Subtype.ext (hi x)
  rw [he]
  exact comap_finPlace ι h

theorem intLocalRestrict_card :
    Nat.card (intLocalRestrict K E hi ι).range =
      (finPlace E ι).asIdeal.ramificationIdx (𝓞 K) := by
  have h : K ≤ E := by
    intro x hx
    have he : (algebraMap K E ⟨x,hx⟩ : ℂ) = x := hi ⟨x,hx⟩
    rw [← he]
    exact (algebraMap K E ⟨x,hx⟩).property
  rw [← Subgroup.index_ker, intLocalRestrict_ker]
  change (localInertia E ι).relIndex (localInertia K ι) = (finPlace E ι).relE (algebraMap K E)
  apply Nat.eq_of_mul_eq_mul_right (finPlace K ι).e_pos
  rw [relIndex_localInertia_of_le ι h, FinPlace.e_eq (int_local_comap K E hi ι), mul_comm]

theorem intLocalRestrict_range :
    (intLocalRestrict K E hi ι).range = (finPlace E ι).asIdeal.inertia Gal(E/K) := by
  apply Subgroup.eq_of_le_of_card_ge (intLocalRestrict_le K E hi ι)
  rw [intLocalRestrict_card, Bridge434.inertia_card K E
    ((finPlace E ι).asIdeal.under (𝓞 K)) (finPlace E ι).asIdeal (finPlace E ι).ne_bot]

#print axioms intLocalRestrict_range
end Q478.External

