import EtaleSplit

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem galois_intermediate_lifts {K M Ω : Type} [Field K] [Field M] [Field Ω] [Algebra K M]
    [IsGalois K M] (L : IntermediateField K M)
    (i : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of M))
    (j : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of L))
    (h : i ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) =
      j ≫ Spec.map (CommRingCat.ofHom (algebraMap K L))) :
    ∃ σ : M ≃ₐ[K] M, j = i ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L M)) := by
  let f : M →+* Ω := (Spec.preimage i).hom
  let g : L →+* Ω := (Spec.preimage j).hom
  have hi : Spec.map (CommRingCat.ofHom f) = i := Spec.map_preimage _
  have hj : Spec.map (CommRingCat.ofHom g) = j := Spec.map_preimage _
  rw [← hi, ← hj, ← Spec.map_comp, ← Spec.map_comp] at h
  have hb := congrArg Quiver.Hom.unop (Scheme.Spec.map_injective h)
  letI : Algebra K Ω := (f.comp (algebraMap K M)).toAlgebra
  let fK : M →ₐ[K] Ω := { f with commutes' := fun _ => rfl }
  let gK : L →ₐ[K] Ω :=
    { g with
      commutes' := fun x => congrArg
        (fun k : CommRingCat.of K ⟶ CommRingCat.of Ω => k.hom x) hb.symm }
  obtain ⟨σ, hσ⟩ := galois_intermediate_embedding L fK gK
  refine ⟨σ, ?_⟩
  rw [← hi, ← hj, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact hσ x

#print axioms galois_intermediate_lifts
end Bridge434.Cech
