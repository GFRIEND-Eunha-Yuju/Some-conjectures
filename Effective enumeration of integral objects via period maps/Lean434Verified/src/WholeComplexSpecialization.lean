import WholeParameterPatch
import WholeGeometricSpecialization

/-! # Proposition 4.2: from a complex window to an algebraic patch

Only the node with its action and its permitted locus are prescribed over
the algebraic numbers. We spread a complex window on the whole cover and
choose one specialization for the action, target and dominant morphism. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Spread
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S}

/-- The complex data before choosing any model or any number field.
In particular the projection is required to be finite étale surjective on
all of the node, not just on the domain of the map to `W`. -/
def ComplexWindow {X : Scheme.{0}} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}
    (C : AtlasAction D a π) (R : X.Opens) : Prop :=
  ∃ (V : Scheme.{0}) (q : V ⟶ X) (_ : IsFinite q) (_ : Etale q) (_ : Surjective q)
    (E : AtlasAction D (q ≫ a) (q ≫ π)) (_ : E.Equivariant C q)
    (U : V.Opens) (_ : (U : Set V).Nonempty) (_ : E.Saturated U) (_ : U ≤ q ⁻¹ᵁ R)
    (W : SchFT ℂ) (_ : Smooth W.π) (_ : IsProjective W.π) (_ : IsIntegral W.X)
    (_ : 0 < topologicalKrullDim W.X) (_ : Big (canonical W.π))
    (g : U.toScheme ⟶ W.X) (_ : IsDominant g), E.Invariant U g ∧ g ≫ W.π = U.ι ≫ q ≫ π

variable [GroupoidLaws D] [QuasiCompact D.t] [QuasiSeparated D.t] [LocallyOfFiniteType D.p]
  {Z : SchFT qbar} {a : Z.X ⟶ D.U} {b : Sp qbar ⟶ S} (ea : a ≫ D.p = Z.π ≫ b)
  (C : AtlasAction D a Z.π) (R : Z.X.Opens)

include ea in
theorem geometric_of_parameter_patch {X V T : SchFT ℂ}
    (q : V ⟶ Z.baseChange (parameterMap ⊤)) (j : X ⟶ V) (g : X ⟶ T)
    [IsFinite q.hom] [Etale q.hom] [Surjective q.hom] [IsOpenImmersion j.hom]
    [Smooth T.π] [IsProjective T.π] [IsIntegral T.X] [IsDominant g.hom]
    (hd : 0 < topologicalKrullDim T.X) (hb : Big (canonical T.π))
    (h : ParameterPatch C R (parameterMap ⊤) q j g) : GeometricPatch C R := by
  obtain ⟨A,hA,X',V',Y,q',j',g',x,y,hcomm,hf,het,hs,hi,hsm,hpr,hP⟩ :=
    parameter_model ea C R q j g h
  obtain ⟨U,hu,hr⟩ := model_range hcomm
  obtain ⟨E,he,ho,hR⟩ := hP
  obtain ⟨hsat,hinv⟩ := ho.image
  let d := Sp.map (algebraMap qbar A)
  have hle := OpenSpread.image_top_le_of_preimage_eq_top hR j'.hom q'.hom (Z.cart d).hom rfl
  refine geometric_of_model C R (Z.cart d).pb he hsat hle y hd hb hinv ?_ U hu ?_
  · apply AtlasAction.openImageMap_over (π := X'.π)
    · rw [q'.over,j'.over]
    · rw [Category.assoc,g'.over]
  · unfold AtlasAction.openImageMap
    rwa [OpenSpread.range_isoImage_top_inv_comp]

/-- This is the pullback of a *fixed* algebraic node with its action.
No comparison with a second normalization is implicit in the definition. -/
def ComplexPatch : Prop :=
  ComplexWindow (C.baseChange (Z.cart (parameterMap ⊤)).pb) ((Z.cart (parameterMap ⊤)).hom ⁻¹ᵁ R)

include ea in
theorem geometric_of_complex_patch (h : ComplexPatch C R) : GeometricPatch C R := by
  obtain ⟨V,q,hf,het,hs,E,he,L,_,hsat,hle,T,hsm,hpr,hi,hd,hb,g,hg,hinv,eg⟩ := h
  let N := Z.baseChange (parameterMap ⊤)
  have : IsSFT q := {}
  let V' : SchFT ℂ := ⟨V,q ≫ N.π⟩
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian V'.π
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace V'.π
  have : AlgebraicGeometry.IsNoetherian V := {}
  have : IsSFT L.ι := {}
  let X : SchFT ℂ := ⟨L.toScheme,L.ι ≫ q ≫ N.π⟩
  let Q : V' ⟶ N := ⟨q,rfl⟩
  let J : X ⟶ V' := ⟨L.ι,rfl⟩
  let G : X ⟶ T := ⟨g,eg⟩
  refine geometric_of_parameter_patch ea C R Q J G hd hb ⟨E,he,WindowOperator.of_invariant hsat hinv,?_⟩
  change (L.ι ≫ q ≫ (Z.cart (parameterMap ⊤)).hom) ⁻¹ᵁ R = ⊤
  rw [Scheme.Hom.comp_preimage,Scheme.Hom.comp_preimage]
  exact top_unique (L.ι_preimage_self ▸ L.ι.preimage_mono hle)

#print axioms geometric_of_parameter_patch
#print axioms geometric_of_complex_patch
end
end Positive.Whole
