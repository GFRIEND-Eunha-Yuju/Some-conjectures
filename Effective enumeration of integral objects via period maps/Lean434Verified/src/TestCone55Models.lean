import OAI.AlgebraicGeometry.SectionFields.EffectiveSystems
import TestCone55Differential
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Positive
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 5000

lemma scalar_eq (X : ComplexVariety) (x : X.scheme) :
    algebraMap ℂ (X.scheme.presheaf.stalk x) = X.structural.spOs x := by
  ext a
  erw [Scheme.Hom.spOs_apply, Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply,
      Sp.raw_eq_germ, Scheme.Hom.mapOs_germOs]
  rfl

lemma field_eq {U V : Scheme.{0}} [IsIntegral U] [IsIntegral V] (p : U ⟶ V) [IsDominant p] :
    functionFieldPullback p = p.mapFn := by
  let z := genericPoint U
  apply IsFractionRing.ringHom_ext (A := V.presheaf.stalk (p z))
  intro a
  exact (functionFieldPullback_stalk p z a).trans (p.mapFn_toFn z a).symm

lemma model_birational {X : ComplexVariety} (Y : BirationalModel X) :
    Scheme.BirationalOver Y.morphism (𝟙 X.scheme) := by
  have := Y.proper
  have h : Birat Y.morphism := by
    apply birat_iff_bijective_mapFn.mpr
    rw [← field_eq,← Y.induced]
    exact Y.fieldEquiv.bijective
  obtain ⟨V,i,hi,hd,ho,hf⟩ := h
  exact (i.birationalOver Y.morphism _ rfl).symm.trans
    ((i ≫ Y.morphism).birationalOver _ _ (Category.comp_id _))

lemma normal_model {X : ComplexVariety} (h : X.IsNormal) : nnNormal X.scheme :=
  fun x ↦ ⟨inferInstance,h x⟩

lemma birat_of_over {U V : Scheme.{0}} (p : U ⟶ V)
    (hb : Scheme.BirationalOver p (𝟙 V)) : Birat p := by
  obtain ⟨a, ha⟩ := hb
  change a.iso.hom ≫ a.target.ι ≫ 𝟙 _ = a.source.ι ≫ p at ha
  rw [Category.comp_id] at ha
  have : IsDominant a.target.ι := ⟨by unfold DenseRange; rw [a.target.range_ι]; exact a.dense_target⟩
  refine ⟨_,a.source.ι,inferInstance,⟨by unfold DenseRange; rw [a.source.range_ι]; exact a.dense_source⟩,?_⟩
  rw [← ha]
  exact ⟨inferInstance,inferInstance⟩

def makeModel {X Y : ComplexVariety} (h : Y.IsNormal) (p : Y.scheme ⟶ X.scheme)
    [IsProper p] (hb : Scheme.BirationalOver p (𝟙 _)) (e : p ≫ X.structural = Y.structural) :
    BirationalModel X := by
  have hp := birat_of_over p hb
  have := hp.isDominant
  let g : X.scheme.functionField →ₐ[ℂ] Y.scheme.functionField := {
    p.mapFn with
    commutes' := by
      intro a
      change p.mapFn (algebraMap ℂ (X.scheme.presheaf.stalk (genericPoint X.scheme)) a) =
        algebraMap ℂ (Y.scheme.presheaf.stalk (genericPoint Y.scheme)) a
      rw [scalar_eq,scalar_eq,← e]
      exact (p.spFn_comp X.structural a).symm }
  exact ⟨Y,h,p,inferInstance,e,inferInstance,AlgEquiv.ofBijective g hp.bijective_mapFn,
    (field_eq p).symm⟩
