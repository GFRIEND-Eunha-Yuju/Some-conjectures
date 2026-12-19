import IntRamification
import IntFilterAut

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Q478.External

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 220000

variable {K : Type} [Field K] [NumberField K]
    {E : IntermediateField ℚ ℂ} [NumberField E] [Algebra K E] [IsGalois K E]

theorem int_away_ramification (L : IntermediateField K E)
    (b : List E) (hb : IntermediateField.adjoin K {x | x ∈ b} = L)
    (n : ℕ) (σ : Fin n → Gal(E/K))
    (hσ : ∀ g : Gal(E/K), g ∉ L.fixingSubgroup ↔ ∃ i, σ i = g)
    (d : ℕ) (hx : ∀ x ∈ b, IsIntegral ℤ ((d : E) * x))
    (hy : ∀ i, ∀ x ∈ b, IsIntegral ℤ ((d : E) * (σ i x - x)⁻¹))
    (w : FinPlace E) (hd : (d : 𝓞 E) ∉ w.asIdeal) :
    (w.asIdeal.under (𝓞 L)).ramificationIdx (𝓞 K) = 1 := by
  rw [int_ramification_iff L w n σ hσ]
  intro i hi
  apply (hσ (σ i)).mpr ⟨i, rfl⟩
  rw [int_fix_generators L b hb (σ i)]
  suffices ∀ x ∈ b, σ i x = x by
    simpa using (List.map_eq_map_iff (g := id) (f := σ i) (l := b)).mpr this
  intro x hxb
  by_contra hne
  let a : 𝓞 E := ⟨(d : E) * x, hx x hxb⟩
  let c : 𝓞 E := ⟨(d : E) * (σ i x - x)⁻¹, hy i x hxb⟩
  have he : c * (intRingAut ((σ i).restrictScalars ℚ).toAlgHom a - a) =
      (d : 𝓞 E) * (d : 𝓞 E) := by
    apply RingOfIntegers.ext
    change ((d : E) * (σ i x - x)⁻¹) * (σ i ((d : E) * x) - (d : E) * x) =
      algebraMap (𝓞 E) E ((d : 𝓞 E) * (d : 𝓞 E))
    rw [map_mul, map_natCast, ← mul_sub, map_mul, map_natCast,
      mul_mul_mul_comm, inv_mul_cancel₀ (sub_ne_zero.mpr hne), mul_one]
  have hm := w.asIdeal.mul_mem_left c (hi a)
  rw [he] at hm
  have hp : w.asIdeal.IsPrime := inferInstance
  exact hp.mul_notMem hd hd hm

#print axioms int_away_ramification

end Q478.External
