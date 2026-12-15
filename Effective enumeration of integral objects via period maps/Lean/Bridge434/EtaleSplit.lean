import Mathlib

namespace Bridge434.Cech

variable {K M Ω : Type} [Field K] [Field M] [Field Ω] [Algebra K M]

theorem galois_intermediate_embedding [IsGalois K M] [Algebra K Ω]
    (L : IntermediateField K M) (i : M →ₐ[K] Ω) (j : L →ₐ[K] Ω) :
    ∃ σ : M ≃ₐ[K] M, ∀ x : L, j x = i (σ (x : M)) := by
  have hN : Normal K M := inferInstance
  have hs (x : M) : IsIntegral K x ∧ ((minpoly K x).map (algebraMap K Ω)).Splits := by
    refine ⟨hN.isIntegral x, ?_⟩
    have h := (hN.splits x).map i.toRingHom
    rw [Polynomial.map_map, show i.toRingHom.comp (algebraMap K M) = algebraMap K Ω from RingHom.ext (fun y => i.commutes y)] at h
    exact h
  obtain ⟨g, hg⟩ := IntermediateField.exists_algHom_of_splits hs j
  letI : Algebra M Ω := i.toRingHom.toAlgebra
  letI : IsScalarTower K M Ω := IsScalarTower.of_algebraMap_eq (fun x => (i.commutes x).symm)
  let e := Normal.algHomEquivAut (F := K) (E := M) (K₁ := Ω)
  refine ⟨e g, fun x => ?_⟩
  exact (DFunLike.congr_fun hg x).symm.trans (DFunLike.congr_fun (e.symm_apply_apply g) (x : M)).symm

theorem galois_same_restriction (L : IntermediateField K M) (σ τ : M ≃ₐ[K] M) :
    (∀ x : L, σ (x : M) = τ (x : M)) ↔ τ⁻¹ * σ ∈ L.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    change τ.symm (σ x) = x
    rw [show σ x = τ x from h ⟨x, hx⟩, τ.symm_apply_apply]
  · intro h x
    have he : τ.symm (σ (x : M)) = (x : M) := h x x.property
    exact (τ.symm_apply_eq).mp he

#print axioms galois_intermediate_embedding
#print axioms galois_same_restriction
end Bridge434.Cech
