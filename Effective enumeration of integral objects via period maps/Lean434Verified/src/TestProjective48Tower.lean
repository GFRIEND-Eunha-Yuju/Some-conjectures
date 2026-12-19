import TestProjective47Coordinates

/-! # Allow the projective modification itself to appear after finite extension

The intermediate extension only chooses a model. The finite extension produced by
specializing the whole cover and its window need not be the same. Paste the two
cartesian squares; no descent of that intermediate model to the ground field is used. -/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Whole
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {S Z Y : Scheme.{0}} {K F : IntermediateField ℚ ℂ} {D : Atlas S}
  {z : Z ⟶ Sp K} {α : Z ⟶ D.U} {y : Y ⟶ Sp F} {u : Y ⟶ Z}

theorem HasAtlasCertificate.tower (h : K ≤ F)
    (s : IsPullback u y z (Sp.map (IntermediateField.inclusion h).toRingHom))
    (hc : HasAtlasCertificate D (u ≫ α) y) : HasAtlasCertificate D α z := by
  obtain ⟨L,hL,k,T,v,t,f,A,C⟩ := hc
  have g := f.paste_horiz s
  rw [← Sp.map_comp] at g
  refine ⟨L,hL,h.trans k,T,v ≫ u,t,g,?_⟩
  rw [Category.assoc]
  exact ⟨A,C⟩

namespace ProjectiveModel
/-- A single arithmetic node, not assumed normal, irreducible or equidimensional.
The intermediate field may depend on the node. The isomorphism open is chosen
on that model, *not* required to be pulled back from the ground field. -/
def AfterExtension (D : Atlas S) (α : Z ⟶ D.U) (z : Z ⟶ Sp K) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F)
    (Y : Scheme.{0}) (u : Y ⟶ Z) (y : Y ⟶ Sp F)
    (_ : IsPullback u y z (Sp.map (IntermediateField.inclusion h).toRingHom))
    (A : AtlasAction D (u ≫ α) y) (N : Scheme.{0}) (p : N ⟶ Y) (_ : IsProjective p)
    (B : AtlasAction D (p ≫ u ≫ α) (p ≫ y)) (_ : B.Equivariant A p)
    (O : Y.Opens) (_ : A.Saturated O) (_ : Dense (O : Set Y)) (_ : IsIso (p ∣_ O))
    (σ : F →+* ℂ) (W : Scheme.{0}) (v : W ⟶ N) (π : W ⟶ Sp ℂ) (a : W ⟶ D.U)
    (C : AtlasAction D a π) (_ : IsPullback v π (p ≫ y) (Sp.map σ))
    (_ : (C.compBase (Sp.map σ)).Equivariant B v), ComplexWindow C (v ⁻¹ᵁ (p ⁻¹ᵁ O))

variable [GroupoidLaws D] [QuasiCompact D.t] [QuasiSeparated D.t] [LocallyOfFiniteType D.p]

theorem AfterExtension.descend {b : Sp K ⟶ S} [IsAffineHom z] [LocallyOfFiniteType z]
    (e : z ≫ b = α ≫ D.p) (hw : AfterExtension D α z) : HasAtlasCertificate D α z := by
  obtain ⟨F,hF,h,Y,u,y,s,A,N,p,hp,B,eq,O,hs,hd,hi,σ,W,v,π,a,C,t,hv,w⟩ := hw
  have : IsAffineHom y := MorphismProperty.of_isPullback s inferInstance
  have : LocallyOfFiniteType y := MorphismProperty.of_isPullback s inferInstance
  have e' : y ≫ Sp.map (IntermediateField.inclusion h).toRingHom ≫ b = (u ≫ α) ≫ D.p := by
    rw [← Category.assoc,← s.w,Category.assoc,e,Category.assoc]
  exact HasAtlasCertificate.tower h s (certificate e' p B eq O hs hd hi t hv w)
end ProjectiveModel
#print axioms HasAtlasCertificate.tower
#print axioms ProjectiveModel.AfterExtension.descend
end
end Positive.Whole
