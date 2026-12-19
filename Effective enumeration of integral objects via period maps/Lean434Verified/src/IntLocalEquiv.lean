import IntLocalCoordinates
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




theorem intLocalCoordinates_iff {B : Type*} [MulAction Gal(E/K) B] (b : B)
    (x : List (IntermediateField.fixedField (MulAction.stabilizer Gal(E/K) b)))
    (v : FinPlace K) :
    let L := IntermediateField.fixedField (MulAction.stabilizer Gal(E/K) b)
    (∃ (q : Ideal (𝓞 L)) (_ : q.IsPrime),
      q.LiesOver v.asIdeal ∧ q.ramificationIdx (𝓞 K) = 1 ∧
      ∀ z ∈ x, Bridge434.Inertia.integralAt q z) ↔
    ∃ (r : Nat.Primes) (j : qbar →+* Qpbar r), finPlace K j = v ∧
      (∀ g : localInertia K j, intLocalRestrict K E hi j g • b = b) ∧
      ∀ z ∈ x, ‖j (inclQbar E (z : E))‖ ≤ 1 := by
  intro L
  constructor
  · rintro ⟨q,hq,hv,he,hx⟩
    obtain ⟨⟨P,hP,hPq⟩⟩ := (inferInstance : Nonempty (q.primesOver (𝓞 E)))
    haveI : P.LiesOver v.asIdeal := Ideal.LiesOver.trans P q v.asIdeal
    let w : FinPlace E := ⟨P,hP,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
    obtain ⟨j,hj⟩ := exists_finPlace E w
    refine ⟨w.resPrime,j,?_,(intLocalFixed_iff K E hi j b).mp ?_,?_⟩
    · rw [← int_local_comap K E hi j, hj]
      exact IsDedekindDomain.HeightOneSpectrum.ext (P.over_def v.asIdeal).symm
    · rw [hj]
      change (P.under (𝓞 L)).ramificationIdx (𝓞 K) = 1
      rwa [← P.over_def q]
    · intro z hz
      change ‖emb E j (algebraMap L E z)‖ ≤ 1
      rw [← abv_finPlace, ← int_at_under, hj]
      change Bridge434.Inertia.integralAt (P.under (𝓞 L)) z
      rw [← P.over_def q]
      exact hx z hz
  · rintro ⟨r,j,rfl,hb,hx⟩
    exact intLocalCoordinates K E hi j b hb x hx

#print axioms intLocalCoordinates_iff
end Q478.External
