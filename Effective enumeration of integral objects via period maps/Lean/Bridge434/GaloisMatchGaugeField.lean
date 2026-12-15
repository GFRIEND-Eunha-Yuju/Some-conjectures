import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Bridge434.Cech
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1500
set_option backward.isDefEq.respectTransparency false

theorem galois_lifts {K M Ω : Type} [Field K] [Field M] [Field Ω] [Algebra K M]
    [IsGalois K M] (i j : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of M))
    (h : i ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) =
      j ≫ Spec.map (CommRingCat.ofHom (algebraMap K M))) :
    ∃ σ : M ≃ₐ[K] M, j = i ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
  let f : M →+* Ω := (Spec.preimage i).hom
  let g : M →+* Ω := (Spec.preimage j).hom
  have hi : Spec.map (CommRingCat.ofHom f) = i := Spec.map_preimage _
  have hj : Spec.map (CommRingCat.ofHom g) = j := Spec.map_preimage _
  rw [← hi, ← hj, ← Spec.map_comp, ← Spec.map_comp] at h
  have hb := congrArg Quiver.Hom.unop (Scheme.Spec.map_injective h)
  letI : Algebra K Ω := (f.comp (algebraMap K M)).toAlgebra
  letI : Algebra M Ω := f.toAlgebra
  letI : IsScalarTower K M Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let gK : M →ₐ[K] Ω :=
    { g with
      commutes' := fun x => congrArg
        (fun k : CommRingCat.of K ⟶ CommRingCat.of Ω => k.hom x) hb.symm }
  let e := Normal.algHomEquivAut (F := K) (E := M) (K₁ := Ω)
  refine ⟨e gK, ?_⟩
  rw [← hi, ← hj, ← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact (DFunLike.congr_fun (e.symm_apply_apply gK) x).symm

#print axioms galois_lifts
end Bridge434.Cech
