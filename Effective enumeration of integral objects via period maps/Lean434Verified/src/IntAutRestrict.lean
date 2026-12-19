import IntEnum


open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open IntermediateField

namespace Q478.External

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1500

variable {K : Type} [Field K] [NumberField K]
    (E : IntermediateField ℚ ℂ) [NumberField E] [Algebra K E]

theorem int_base_fixed (k : List K) (hk : IntermediateField.adjoin ℚ {x | x ∈ k} = ⊤)
    (σ : GQ) :
    σ ∈ GK (genField ((k.map (algebraMap K E)).map (inclQbar E))) ↔
    ∀ x : K, σ (inclQbar E (algebraMap K E x)) = inclQbar E (algebraMap K E x) := by
  rw [mem_GK_genField]
  let f := (IntermediateField.inclusion (nf_le_qbar E)).comp
    (IsScalarTower.toAlgHom ℚ K E)
  have he : ∀ x, inclQbar E (algebraMap K E x) = f x := fun _ => rfl
  rw [show ((k.map (algebraMap K E)).map (inclQbar E)) = k.map f by
    rw [List.map_map]; rfl, List.map_map, List.map_eq_map_iff]
  simp only [Function.comp_apply, he]
  refine ⟨fun h x => ?_, fun h x _ => h x⟩
  have hx : x ∈ IntermediateField.adjoin ℚ {x | x ∈ k} := by rw [hk]; trivial
  induction hx using adjoin_induction with
  | mem => exact h _ ‹_›
  | algebraMap => rw [f.commutes, σ.commutes]
  | add _ _ _ _ ih ih' => rw [map_add, map_add, ih, ih']
  | mul _ _ _ _ ih ih' => rw [map_mul, map_mul, ih, ih']
  | inv _ _ ih => rw [map_inv₀, map_inv₀, ih]

theorem int_restrict_exists [IsGalois K E] (σ : GQ)
    (hs : ∀ x : K, σ (inclQbar E (algebraMap K E x)) = inclQbar E (algebraMap K E x)) :
    ∃ g : Gal(E/K), ∀ x : E, inclQbar E (g x) = σ (inclQbar E x) := by
  letI : Algebra E qbar := (IntermediateField.inclusion (nf_le_qbar E)).toRingHom.toAlgebra
  letI : Algebra K qbar := ((algebraMap E qbar).comp (algebraMap K E)).toAlgebra
  letI : IsScalarTower K E qbar := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let τ : qbar →ₐ[K] qbar := { σ.toRingHom with commutes' := hs }
  exact ⟨τ.restrictNormal' E, fun x => τ.restrictNormal_commutes E x⟩

theorem int_lift_exists (g : Gal(E/K)) :
    ∃ σ : GQ, ∀ x : E, σ (inclQbar E x) = inclQbar E (g x) := by
  letI : Algebra E qbar := (IntermediateField.inclusion (nf_le_qbar E)).toRingHom.toAlgebra
  exact ⟨(g.restrictScalars ℚ).liftNormal qbar,
    fun x => (g.restrictScalars ℚ).liftNormal_commutes qbar x⟩

#print axioms int_base_fixed
#print axioms int_restrict_exists
#print axioms int_lift_exists

end Q478.External

