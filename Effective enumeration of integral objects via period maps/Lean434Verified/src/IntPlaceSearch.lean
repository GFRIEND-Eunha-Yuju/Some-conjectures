import IntPrimePlace
import IntPrimeEnum
import IntPlace

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Q478.External

set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 1000

abbrev IntPlaceCode (E : IntermediateField ℚ ℂ) [NumberField E] (d : ℕ) :=
  {P : (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)}) → Prop // intPrimeTest P}

variable (E : IntermediateField ℚ ℂ) [NumberField E] (d : ℕ) (hd : 0 < d)

noncomputable def intDecodePlace (P : IntPlaceCode E d) : FinPlace E :=
  Classical.choose ((int_prime_correspondence E d hd P.val).mp P.property)

theorem intDecodePlace_spec (P : IntPlaceCode E d) :
    (d : 𝓞 E) ∈ (intDecodePlace E d hd P).asIdeal ∧
      ∀ x : 𝓞 E, P.val (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 E)}) x) ↔
        x ∈ (intDecodePlace E d hd P).asIdeal :=
  Classical.choose_spec ((int_prime_correspondence E d hd P.val).mp P.property)

theorem int_exists_place_iff (good : FinPlace E → Prop) :
    (∃ v : FinPlace E, (d : 𝓞 E) ∈ v.asIdeal ∧ good v) ↔
    ∃ P : IntPlaceCode E d, good (intDecodePlace E d hd P) := by
  constructor
  · rintro ⟨v, hv, hg⟩
    let P : IntPlaceCode E d := ⟨fun y => y ∈ intImage E d v.asIdeal,
      (int_prime_correspondence E d hd _).mpr
        ⟨v, hv, fun x => (int_mem_image_iff E d v.asIdeal hv x).symm⟩⟩
    have he : (intDecodePlace E d hd P).asIdeal = v.asIdeal := by
      ext x
      exact ((intDecodePlace_spec E d hd P).2 x).symm.trans
        (int_mem_image_iff E d v.asIdeal hv x).symm
    have eq : intDecodePlace E d hd P = v := by
      exact IsDedekindDomain.HeightOneSpectrum.ext he
    exact ⟨P, eq.symm ▸ hg⟩
  · rintro ⟨P, h⟩
    exact ⟨_, (intDecodePlace_spec E d hd P).1, h⟩

theorem can_int_exists_place :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E], nfData E ⟶ₑ
      INPUT d : ℕ, ALL (_ : 0 < d) (good : FinPlace E → Prop),
      (ALL (v : FinPlace E) (_ : (d : 𝓞 E) ∈ v.asIdeal),
        getE (fun x => x ∈ v.asIdeal) ⟶ₑ getE (good v)) ⟶ₑ
      getE (∃ v : FinPlace E, (d : 𝓞 E) ∈ v.asIdeal ∧ good v)) := by
  eff_intro E _ h d hd good hg
  rw [int_exists_place_iff E d hd good]
  eff_have hf : finData (IntPlaceCode E d)
  · eff_apply can_int_prime_enum E d hd <;> eff
  eff_have ht : getE (fun P : IntPlaceCode E d => good (intDecodePlace E d hd P))
  · eff_intro P
    eff_apply hg (intDecodePlace E d hd P) (intDecodePlace_spec E d hd P).1
    eff_intro x
    rw [← (intDecodePlace_spec E d hd P).2 x]
    eff
  eff

#print axioms can_int_exists_place

end Q478.External

