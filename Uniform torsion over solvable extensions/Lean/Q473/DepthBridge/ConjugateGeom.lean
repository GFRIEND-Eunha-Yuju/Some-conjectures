import Q473.Variety.Descent

/-! Comparison of the two scalar maps at a residue field of the descent diagram. -/

open CategoryTheory AlgebraicGeometry Q473.Variety

namespace Q473.DepthBridge

/-- Use the first embedding to make the target field an algebra over the
normal extension. The second embedding then restricts to an automorphism. -/
private theorem conjugate_normal_spec (k E : Type) {L : Type}
    [Field k] [Field E] [Field L] [Algebra k E] [Normal k E]
    (a b : Spec (.of L) ⟶ Spec (.of E))
    (h : a ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))) :
    ∃ σ : E ≃ₐ[k] E, a ≫ Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) = b := by
  obtain ⟨i, rfl⟩ := Spec.map_surjective a
  obtain ⟨j, rfl⟩ := Spec.map_surjective b
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff] at h
  let : Algebra E L := i.hom.toAlgebra
  let : Algebra k L := (i.hom.comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let embedding : E →ₐ[k] L :=
    { j.hom with
      commutes' := fun x =>
        congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of L => f.hom x) h.symm }
  refine ⟨embedding.restrictNormal' E, ?_⟩
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun x => embedding.restrictNormal_commutes E x)

variable {K L : Type} [Field K] [Field L]

theorem conjugate_geom (a b : Spec (.of L) ⟶ (geometricSpec K).left)
    (h : a ≫ (geometricSpec K).hom = b ≫ (geometricSpec K).hom) :
    ∃ σ : Field.absoluteGaloisGroup K, a ≫ (specAction σ).left = b := by
  obtain ⟨σ, hσ⟩ := conjugate_normal_spec K (AlgebraicClosure K) a b h
  exact ⟨σ, hσ⟩

theorem conjugate_geom_fixed (F : IntermediateField K (AlgebraicClosure K))
    (a b : Spec (.of L) ⟶ (geometricSpec K).left)
    (h : a ≫ (AbelianVariety.fieldSpecMap F).left =
      b ≫ (AbelianVariety.fieldSpecMap F).left) :
    ∃ σ : Field.absoluteGaloisGroup K, σ ∈ F.fixingSubgroup ∧
      a ≫ (specAction σ).left = b := by
  obtain ⟨σ, hσ⟩ := conjugate_normal_spec ↥F (AlgebraicClosure K) a b h
  refine ⟨σ.restrictScalars K, ?_, hσ⟩
  exact (IntermediateField.mem_fixingSubgroup_iff F (σ.restrictScalars K)).mpr
    (fun x hx => σ.commutes ⟨x, hx⟩)

end Q473.DepthBridge
