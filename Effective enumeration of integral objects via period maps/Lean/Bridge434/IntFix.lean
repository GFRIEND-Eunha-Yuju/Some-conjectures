import IntAction
import IntImage
import IntInertia
import IntAut

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open scoped NumberField

namespace Q478.External

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000

theorem int_fix_iff (E : IntermediateField ℚ ℂ) [NumberField E]
    (d : ℕ) (w : Ideal (𝓞 E)) (hw : (d : 𝓞 E) ∈ w) (σ : 𝓞 E →+* 𝓞 E) :
    (∀ z : 𝓞 E, σ z - z ∈ w) ↔
    ∀ y : 𝓞 E ⧸ Ideal.span {(d : 𝓞 E)}, intAction σ d y - y ∈ intImage E d w := by
  constructor
  · intro h y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [intAction_mk, ← map_sub]
    exact (int_mem_image_iff E d w hw _).mp (h z)
  · intro h z
    rw [int_mem_image_iff E d w hw _, map_sub, ← intAction_mk]
    exact h _

theorem can_int_fix :
    Can (ALL (E : IntermediateField ℚ ℂ) [NumberField E], nfData E ⟶ₑ
      INPUT d : ℕ, ALL (_ : 0 < d) (w : Ideal (𝓞 E)) (_ : (d : 𝓞 E) ∈ w),
      getE (fun y => y ∈ intImage E d w) ⟶ₑ
      INPUT σ : 𝓞 E →+* 𝓞 E, getE (∀ z : 𝓞 E, σ z - z ∈ w)) := by
  eff_intro E _ h d hd w hw hm σ
  rw [int_fix_iff E d w hw σ]
  eff_have hf : finData (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)})
  · eff_apply can_intRing_quot_finData E d hd <;> eff
  eff_have hs : getE (⇑(intAction σ d))
  · eff_change getE (intAction σ d)
    eff
  eff_apply can_int_inertia (𝓞 E ⧸ Ideal.span {(d : 𝓞 E)})
    (⇑(intAction σ d)) (intImage E d w)
  · eff_intro x y
    rw [sub_eq_add_neg]
    eff
  all_goals eff

#print axioms can_int_fix

end Q478.External
