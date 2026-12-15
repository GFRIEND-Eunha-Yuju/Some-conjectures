import PositiveNFAlgebra
import PositiveNFCover
import PositiveNFFields
import OAI.NumberTheory.Transcendence.Geo.Proj.AppLE

open AlgebraicGeometry CategoryTheory
namespace Positive
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 2400
set_option backward.isDefEq.respectTransparency false

private theorem nf_via_global {A B : Type} [CommRing A] [CommRing B]
    {u : ℂ →+* A} {f : A →+* B} (hu : u.FiniteType) (hf : f.IsIntegral)
    {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [Smooth π] [CompactSpace X]
    (b : B →+* Γ(X, ⊤)) (hb : Function.Injective b)
    (he : b.comp (f.comp u) = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ π.appTop).hom) :
    f.Finite := by
  obtain ⟨ι, hι, U, ha, hi, hc⟩ := nf_cover π
  obtain ⟨K, hK, g, hg, hft⟩ := nf_fields π U ha hi hc
  refine nf_finite hu hf (fun i => (g i).comp b) (hg.comp hb) ?_
  intro i
  rw [RingHom.comp_assoc, he]
  exact hft i

variable {U W : Scheme.{0}} (j : U ⟶ W) (π : W ⟶ Sp ℂ)
    [QuasiCompact j] [QuasiSeparated j]

private theorem nf_app_comp (A : W.Opens) :
    π.appLE ⊤ A le_top ≫ j.app A ≫ (j ⁻¹ᵁ A).topIso.inv =
      ((j ⁻¹ᵁ A).ι ≫ j ≫ π).appTop := by
  rw [Scheme.Opens.topIso_inv_eq_appLE, j.app_eq_appLE, ← Category.assoc,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact ((j ⁻¹ᵁ A).ι ≫ j ≫ π).appLE_eq_app

private theorem nf_app_finite [LocallyOfFiniteType π] [Smooth (j ≫ π)]
    (A : W.Opens) (hA : IsAffineOpen A) : (j.fromNormalization.app A).hom.Finite := by
  have : CompactSpace (j ⁻¹ᵁ A).toScheme :=
    isCompact_iff_compactSpace.mp (j.isCompact_preimage hA.isCompact)
  letI := (j.app A).hom.toAlgebra
  let b := (j.normalizationObjIso hA).hom ≫
    CommRingCat.ofHom (integralClosure Γ(W,A) Γ(U,j ⁻¹ᵁ A)).val.toRingHom ≫
    (j ⁻¹ᵁ A).topIso.inv
  have hb : Function.Injective b.hom :=
    (ConcreteCategory.bijective_of_isIso (j ⁻¹ᵁ A).topIso.inv).1.comp
      (Subtype.val_injective.comp
        (ConcreteCategory.bijective_of_isIso (j.normalizationObjIso hA).hom).1)
  have hu : (Scheme.ΓSpecIso (.of ℂ)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2
  refine nf_via_global ((π.finiteType_appLE (isAffineOpen_top _) hA le_top).comp hu)
    (IsIntegralHom.isIntegral_app _ A hA) ((j ⁻¹ᵁ A).ι ≫ j ≫ π) b.hom hb ?_
  change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ π.appLE ⊤ A le_top ≫
    j.fromNormalization.app A ≫ b).hom = _
  unfold b
  rw [j.fromNormalization_app hA, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← nf_app_comp j π A]
  rfl

theorem nf_fromNormalization [LocallyOfFiniteType π] [Smooth (j ≫ π)] :
    IsFinite j.fromNormalization where
  toIsAffineHom := (inferInstance : IsIntegralHom j.fromNormalization).toIsAffineHom
  finite_app A hA := nf_app_finite j π A hA

#print axioms nf_fromNormalization
end Positive
