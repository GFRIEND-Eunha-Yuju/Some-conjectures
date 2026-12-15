import LocalFactor
import InertiaModulus

open NumberField Bridge434.Inertia
namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 3600000

theorem factor_test_modulus {K : Type} [Field K] [NumberField K]
    {E : IntermediateField ℚ ℂ} [NumberField E] [Algebra K E] [IsGalois K E]
    (L : IntermediateField K E) (generators : Set E)
    (hgen : IntermediateField.adjoin K generators = L)
    {A : Type} [CommRing A] (v : Ideal (𝓞 K)) (hv : v ≠ ⊥)
    (φ : A →ₐ[ℤ] L) (S : Set A) (hS : Algebra.adjoin ℤ S = ⊤)
    (d : ℕ) (hd : 0 < d) (hdv : (d : 𝓞 K) ∈ v) (a : A → 𝓞 L)
    (ha : ∀ z ∈ S, (d : L) * φ z = (a z : L)) :
    (∃ (p : Ideal (𝓞 L)) (_ : p.IsPrime), p.LiesOver v ∧
      p.ramificationIdx (𝓞 K) = 1 ∧
      ∃! ψ : A →ₐ[ℤ] (localAlgebra (F := L) ℤ p),
        (localAlgebra (F := L) ℤ p).val.comp ψ = φ) ↔
    (∃ w : Ideal (𝓞 E), w.IsPrime ∧ w.LiesOver v ∧
      (∀ σ : Gal(E/K), (∀ t : 𝓞 E ⧸ Ideal.span {(d : 𝓞 E)},
        intAction (intRingAut (σ.toAlgHom.restrictScalars ℚ)) d t - t ∈ intImage E d w) →
        ∀ x ∈ generators, σ x = x) ∧
      ∀ z ∈ S, ∃ t : 𝓞 L ⧸ Ideal.span {(d : 𝓞 L)},
        t ∉ Ideal.map (Ideal.Quotient.mk (Ideal.span {(d : 𝓞 L)})) (w.under (𝓞 L)) ∧
        t * Ideal.Quotient.mk (Ideal.span {(d : 𝓞 L)}) (a z) = 0) := by
  rw [factor_test L v hv φ S hS d hd hdv a ha]
  refine exists_congr fun w => ?_
  have hdw [w.LiesOver v] : (d : 𝓞 E) ∈ w := by
    rw [w.over_def v] at hdv
    simpa only [Ideal.mem_comap, map_natCast] using hdv
  constructor
  · rintro ⟨hw, hwo, hi, hz⟩
    exact ⟨hw, hwo, (inertia_generators_iff w d hdw L generators hgen).mp hi, hz⟩
  · rintro ⟨hw, hwo, hi, hz⟩
    exact ⟨hw, hwo, (inertia_generators_iff w d hdw L generators hgen).mpr hi, hz⟩

#print axioms factor_test_modulus
end Q478.External
