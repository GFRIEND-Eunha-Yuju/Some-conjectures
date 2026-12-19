import IntAutRestrict
import OAI.NumberTheory.Transcendence.Eff.GaloisTransversal

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open IntermediateField

namespace Q478.External

set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1600

theorem can_int_gal_bijective :
    Can (ALL (K : Type) [Field K] [NumberField K]
      (E : IntermediateField ℚ ℂ) [NumberField E] [Algebra K E] [IsGalois K E]
      (k : List K) (_ : IntermediateField.adjoin ℚ {x | x ∈ k} = ⊤),
      nfData E ⟶ₑ getE (k.map (algebraMap K E)) ⟶ₑ
      SOME (n : ℕ) (g : Fin n → Gal(E/K)),
        ensureE (Function.Bijective g)
          (getE n ∧ₑ getE (fun i => ⇑(g i)))) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  eff_intro K _ _ E _ _ _ k hk hE hm
  let F := genField ((k.map (algebraMap K E)).map (inclQbar E))
  eff_obtain n f hf (ha) := can_GK_representatives F E
  · unfold F
    eff
  · eff
  choose g hg using fun i : Fin n => int_restrict_exists (K := K) E (f i).val
    ((int_base_fixed E k hk (f i).val).mp (f i).property)
  eff_use n
  eff_use g
  eff_split
  · eff_split
    · eff
    · eff_intro i x
      eff_change getE (inclQbar E (g i x))
      rw [hg]
      eff
  constructor
  · intro i j hij
    apply (hf (f j)).unique
    · apply (mem_GK E).mpr
      intro x hx
      let y : E := ⟨x.val, hx⟩
      change (f i).val.symm ((f j).val (inclQbar E y)) = inclQbar E y
      rw [← hg j y, ← hij, hg i y, AlgEquiv.symm_apply_apply]
    · rw [inv_mul_cancel]
      exact (GK E).one_mem
  intro τ
  obtain ⟨σ, hσ⟩ := int_lift_exists E τ
  have hs : σ ∈ GK F := by
    apply (int_base_fixed E k hk σ).mpr
    intro x
    rw [hσ, τ.commutes]
  obtain ⟨i, hi, _⟩ := hf ⟨σ, hs⟩
  refine ⟨i, AlgEquiv.ext fun x => ?_⟩
  have he := (mem_GK E).mp hi (inclQbar E x) x.property
  change (f i).val.symm (σ (inclQbar E x)) = inclQbar E x at he
  apply (IntermediateField.inclusion (nf_le_qbar E)).injective
  change inclQbar E (g i x) = inclQbar E (τ x)
  rw [hg, ← hσ]
  exact ((f i).val.symm_apply_eq.mp he).symm

#print axioms can_int_gal_bijective

end Q478.External



