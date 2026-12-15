import CechChart

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem split_fix {K M : Type} [Field K] [Field M] [Algebra K M]
    [IsGalois K M] [FiniteDimensional K M] {B : Type} [MulAction (M ≃ₐ[K] M) B]
    (b : B) (σ τ : M ≃ₐ[K] M)
    (h : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      affineMap (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) b)) M =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
      affineMap (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) b)) M) :
    σ • b = τ • b := by
  unfold affineMap at h
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have e := congrArg Quiver.Hom.unop (Scheme.Spec.map_injective h)
  have hm : τ⁻¹ * σ ∈ MulAction.stabilizer (M ≃ₐ[K] M) b := by
    rw [← IntermediateField.fixingSubgroup_fixedField (MulAction.stabilizer (M ≃ₐ[K] M) b),
      IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have he : σ x = τ x := congrArg (fun f :
      CommRingCat.of (IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[K] M) b)) ⟶
        CommRingCat.of M => f.hom ⟨x, hx⟩) e
    change τ.symm (σ x) = x
    rw [he, τ.symm_apply_apply]
  simpa only [mul_smul, inv_smul_eq_iff] using (MulAction.mem_stabilizer_iff.mp hm)

#print axioms split_fix
end Bridge434.Cech
