import TestDiscrepancy56Stein

/-! Comparing the actual affine Stein spectrum of a proper map with the relative
normalization. The top-open argument uses the section description in Mathlib
`Scheme.Hom.normalizationObjIso_hom_val`; compare OAI's `Completion.Proper.Normalization`.
No connectedness or reducedness of the scheme fibres is needed. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory Set
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
variable {Z X : Scheme.{0}} [IsAffine X] (g : Z ⟶ X) [IsProper g]

lemma stein_app : IsIso g.toNormalization.appTop := by
  let := (g.app ⊤).hom.toAlgebra
  have h : integralClosure Γ(X, ⊤) Γ(Z, g ⁻¹ᵁ ⊤) = ⊤ := by
    rw [integralClosure_eq_top_iff, ← algebraMap_isIntegral_iff, RingHom.algebraMap_toAlgebra]
    exact isIntegral_appTop_of_universallyClosed g
  have hv : IsIso (CommRingCat.ofHom
      (integralClosure Γ(X, ⊤) Γ(Z, g ⁻¹ᵁ ⊤)).val.toRingHom) := by
    rw [h]
    exact inferInstanceAs (IsIso (Subalgebra.topEquiv
      (R := Γ(X, ⊤)) (A := ↑Γ(Z, g ⁻¹ᵁ ⊤))).toCommRingCatIso.hom)
  have hi : IsIso ((g.normalizationObjIso (isAffineOpen_top X)).hom ≫
    (CommRingCat.ofHom (integralClosure Γ(X, ⊤) Γ(Z, g ⁻¹ᵁ ⊤)).val.toRingHom)) := by infer_instance
  rw [g.normalizationObjIso_hom_val] at hi
  simpa only [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, TopologicalSpace.Opens.map_top] using hi

/-- No choice of coordinates for the normalization. The underlying map is
induced by the actual map on global sections, over the original base. -/
def steinBranches (x : X) : ↥(branches g x) ≃ ↥(g.fromNormalization ⁻¹' {x}) := by
  have : IsAffine g.normalization := isAffine_of_isAffineHom g.fromNormalization
  have := stein_app g
  let f := Spec.map g.toNormalization.appTop ≫ g.normalization.isoSpec.inv
  have hf : IsIso f := by unfold f; infer_instance
  have comm : f ≫ g.fromNormalization ≫ X.toSpecΓ = Spec.map g.appTop := by
    unfold f
    rw [Scheme.toSpecΓ_naturality, Category.assoc, ← Category.assoc g.normalization.isoSpec.inv,
      show g.normalization.isoSpec.inv ≫ g.normalization.toSpecΓ = 𝟙 _ from g.normalization.isoSpec.inv_hom_id,
      Category.id_comp, ← Spec.map_comp, ← Scheme.Hom.comp_appTop, g.toNormalization_fromNormalization]
  have hover (b : Spec Γ(Z, ⊤)) : b ∈ branches g x ↔ g.fromNormalization (f b) = x := by
    change Spec.map g.appTop b = X.toSpecΓ x ↔ _
    rw [← comm, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact X.toSpecΓ.isOpenEmbedding.injective.eq_iff
  refine Equiv.ofBijective (fun b ↦ ⟨f b.val, (hover _).mp b.property⟩) ⟨?_,?_⟩
  · intro a b h
    exact Subtype.ext (f.isOpenEmbedding.injective (congrArg Subtype.val h))
  · intro t
    obtain ⟨b,hb⟩ := f.surjective t.val
    exact ⟨⟨b,(hover _).mpr (by rw [hb]; exact t.property)⟩,Subtype.ext hb⟩

#print axioms stein_app
#print axioms steinBranches
end Q478.Discrepancy56
