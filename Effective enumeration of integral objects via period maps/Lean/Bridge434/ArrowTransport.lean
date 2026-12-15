import Mathlib

open NumberField

namespace Q478.External

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 4800000

/-- Transport bounds for a relative intermediate field to its literal
    image in the complex numbers, with the prescribed inclusion of K. -/
theorem arrow_transport (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E]
    (incl : K ≤ E) (d : ℕ) :
    letI : Algebra K E := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    ∀ L : IntermediateField K E,
    (∀ w : Ideal (𝓞 L), w.IsPrime → w ≠ ⊥ → (d : 𝓞 L) ∉ w →
      w.ramificationIdx (𝓞 K) = 1) →
    let L₀ := IntermediateField.lift (L.restrictScalars ℚ)
    ∃ _ : NumberField L₀, ∃ i : K ≤ L₀,
      Module.finrank ℚ L₀ = Module.finrank ℚ L ∧
      (letI : Algebra K L₀ := (IntermediateField.inclusion i).toRingHom.toAlgebra
       ∀ q : Ideal (𝓞 L₀), q.IsPrime → q ≠ ⊥ → (d : 𝓞 L₀) ∉ q →
         q.ramificationIdx (𝓞 K) = 1) := by
  letI : Algebra K E := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  try dsimp only
  intro L hu
  let L₀ := IntermediateField.lift (L.restrictScalars ℚ)
  let e : L ≃ₐ[ℚ] L₀ := IntermediateField.liftAlgEquiv (L.restrictScalars ℚ)
  letI : NumberField L₀ := NumberField.of_ringEquiv L L₀ e.toRingEquiv
  have i : K ≤ L₀ := by
    intro x hx
    exact (IntermediateField.mem_lift (E := L.restrictScalars ℚ)
      (algebraMap K E ⟨x, hx⟩)).mpr (L.algebraMap_mem ⟨x, hx⟩)
  refine ⟨inferInstance, i, e.toLinearEquiv.finrank_eq.symm, ?_⟩
  letI : Algebra K L₀ := (IntermediateField.inclusion i).toRingHom.toAlgebra
  letI : Algebra L₀ L := e.symm.toRingEquiv.toRingHom.toAlgebra
  letI : IsScalarTower K L₀ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  try dsimp only
  intro q hq hne hd
  obtain ⟨⟨w, hw, ho⟩⟩ := (inferInstance : Nonempty (q.primesOver (𝓞 L)))
  have hwne := Ideal.ne_bot_of_liesOver_of_ne_bot hne w
  have hdw : (d : 𝓞 L) ∉ w := by
    intro h
    apply hd
    exact (Ideal.mem_of_liesOver w q _).mpr (by rw [map_natCast]; exact h)
  have hdiv : q.ramificationIdx (𝓞 K) ∣ w.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx_below_dvd (R := 𝓞 K) q w
  rw [hu w hw hwne hdw] at hdiv
  exact Nat.eq_one_of_dvd_one hdiv

#print axioms arrow_transport
end Q478.External



