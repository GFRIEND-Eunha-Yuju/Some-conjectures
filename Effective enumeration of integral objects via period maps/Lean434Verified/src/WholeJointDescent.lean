import WholeCompatibleAction
import WholeTargetDescent

/-! # Descent of the entire geometric patch over the algebraic closure

Proposition 4.2 separates the whole cover from the open on which the
map is defined. We retain that distinction when choosing a common field:
the first extension carries the whole equivariant cover and the target;
the last extension also carries the open and the invariant morphism.
No model of the open, its map, or the chosen cover is input here. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Q478.External
open OAI.NumberTheory.Transcendence OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S} {K : IntermediateField ℚ ℂ}
  {X₀ X : Scheme.{0}} {π : X₀ ⟶ Sp K} {ρ : X ⟶ Sp qbar}
  {a₀ : X₀ ⟶ D.U} {a : X ⟶ D.U} {t : X ⟶ X₀}

/-- The geometric data, with no choice of number field, embedding or section. -/
def GeometricPatch (C : AtlasAction D a ρ) (R : X.Opens) : Prop :=
  ∃ (V : Scheme.{0}) (q : V ⟶ X) (_ : IsFinite q) (_ : Etale q) (_ : Surjective q)
    (E : AtlasAction D (q ≫ a) (q ≫ ρ)) (_ : E.Equivariant C q)
    (U : V.Opens) (_ : (U : Set V).Nonempty) (_ : E.Saturated U) (_ : U ≤ q ⁻¹ᵁ R)
    (W : SchFT qbar) (_ : Smooth W.π) (_ : IsProjective W.π) (_ : GeometricallyIrreducible W.π)
    (_ : IsIntegral W.X) (_ : 0 < topologicalKrullDim W.X) (_ : Big (canonical W.π))
    (g : U.toScheme ⟶ W.X) (_ : IsDominant g), E.Invariant U g ∧ g ≫ W.π = U.ι ≫ q ≫ ρ

/-- The final data, including the section of the specified hyperplane twist. -/
def FieldPatch (A : AtlasAction D a₀ π) (R : X₀.Opens) : Prop :=
  ∃ (V : Scheme.{0}) (q : V ⟶ X₀) (_ : IsFinite q) (_ : Etale q) (_ : Surjective q)
    (E : AtlasAction D (q ≫ a₀) (q ≫ π)) (_ : E.Equivariant A q)
    (U : V.Opens) (_ : (U : Set V).Nonempty) (_ : E.Saturated U) (_ : U ≤ q ⁻¹ᵁ R)
    (W : SchFT K) (_ : Smooth W.π) (_ : IsIntegral W.X) (_ : GeometricallyIrreducible W.π)
    (e : ProjectiveEmbedding W.π) (_ : 0 < topologicalKrullDim W.X) (_ : HyperplaneSection e)
    (g : U.toScheme ⟶ W.X) (_ : IsDominant g), E.Invariant U g ∧ g ≫ W.π = U.ι ≫ q ≫ π

variable [NumberField K]

/-- Simultaneous descent, for every sufficiently large number field and
any specified model of the base. The anchor may be reassociated. -/
theorem descend_geometric_patch [QuasiCompact D.t] [QuasiSeparated D.t]
    [QuasiCompact π] [QuasiSeparated π] [LocallyOfFiniteType π]
    {A : AtlasAction D a₀ π} {C : AtlasAction D a ρ}
    (sx : IsPullback t ρ π (jointBase K)) (ht : (C.compBase (jointBase K)).Equivariant A t)
    (R : X₀.Opens) (h : GeometricPatch C (t ⁻¹ᵁ R)) :
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (k : K ≤ M),
      ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (m : M ≤ F)
        {XF : Scheme.{0}} {uF : XF ⟶ X₀} {πF : XF ⟶ Sp F} {d : XF ⟶ D.U},
        IsPullback uF πF π (Sp.map (IntermediateField.inclusion (k.trans m)).toRingHom) →
        uF ≫ a₀ = d → ∃ H : AtlasAction D d πF,
        (H.compBase (Sp.map (IntermediateField.inclusion (k.trans m)).toRingHom)).Equivariant A uF ∧
        FieldPatch H (uF ⁻¹ᵁ R) := by
  obtain ⟨V,q,hq,he,hs,E,heq,U,hne,hU,hle,W,hsm,hpr,hgi,hi,hd,hb,g,hg,hInv,eg⟩ := h
  obtain ⟨L,hL,k,dc⟩ := descend_equivariant_cover sx ht.anchor C q E heq
  obtain ⟨J,hJ,Y,hys,hyp,hyg,hyi,ey,y,_,sy,hdy,hby⟩ := descend_target W hd hb
  let B := L ⊔ J
  have hB : NumberField B := inferInstanceAs (NumberField ↥(L ⊔ J))
  have l : L ≤ B := le_sup_left
  have j : J ≤ B := le_sup_right
  let r := Sp.map (IntermediateField.inclusion (k.trans l)).toRingHom
  have sb := IsPullback.of_hasPullback π r
  obtain ⟨xB,cB,ex⟩ := field_stage_comparison (k.trans l) sx sb
  let AB := A.baseChange sb
  have haB : (AB.compBase r).Equivariant A (pullback.fst π r) := A.baseChange_equivariant sb
  have hxB : (C.compBase (jointBase B)).Equivariant AB xB :=
    AtlasAction.equivariant_to_stage ht sb cB.w ex
  obtain ⟨VB,qB,bB,sq,hqB,hetB,hsB,G,⟨hbB,hG⟩,_⟩ := dc B l AB sb cB ex rfl hxB
  obtain ⟨YB,vB,syB,hsmB,hiB,hgiB,_,_,_,_,hdB,_,hsecB,_⟩ :=
    target_over_extension j Y ey hdy (hyperplaneSection_of_big ey hby)
  have : GeometricallyIrreducible YB.π := MorphismProperty.of_isPullback syB hyg
  obtain ⟨yB,cyB,eyB⟩ := field_stage_comparison j sy syB
  obtain ⟨M,hM,mB,dp⟩ := descend_patch_to_models (sq.paste_vert cB) cyB hbB U hne hU g hInv eg
  refine ⟨M,hM,(k.trans l).trans mB,?_⟩
  intro F hF m XF uF πF d sF ed
  obtain ⟨xF,cF,exF⟩ := field_stage_comparison ((k.trans l).trans (mB.trans m)) sx sF
  obtain ⟨w,sw,ew,ew'⟩ := field_stage_factor (k.trans l) (mB.trans m) sb sF cB cF (exF.trans ex.symm)
  have eα : w ≫ pullback.fst π r ≫ a₀ = d := by rw [← Category.assoc,ew,ed]
  obtain ⟨H,hH,_⟩ := intermediate_action (mB.trans m) sw cF ew' eα hxB
  obtain ⟨VF,qF,z,bF,P,sp,sc,ez,hP,hbF⟩ := extend_cover_model (mB.trans m) sw cF ew' hH sq hG hbB
  obtain ⟨YF,vF,syF,hsmF,hiF,_,_,_,_,_,hdF,_,hsecF,_⟩ :=
    target_over_extension (mB.trans m) YB (embeddingBase syB ey) hdB hsecB
  have hgF : GeometricallyIrreducible YF.π := MorphismProperty.of_isPullback syF
    (inferInstanceAs (GeometricallyIrreducible YB.π))
  obtain ⟨yF,cyF,eyF⟩ := field_stage_comparison (mB.trans m) cyB syF
  obtain ⟨UF,gF,b,hn,eu,hdom,egF,_,_,_,_,_,hact⟩ :=
    dp F m (sp.paste_vert sw) syF (sc.paste_vert cF) cyF ez eyF
  obtain ⟨hsat,hinv⟩ := hact P hbF
  obtain ⟨hfin,het,hsur⟩ := (finite_etale_surjective_iff_of_field cF sc).mp ⟨hq,he,hs⟩
  refine ⟨H,?_,VF,qF,hfin,het,hsur,P,hP,UF,hn,hsat,?_,YF,hsmF,hiF,hgF,
    embeddingBase syF (embeddingBase syB ey),hdF,hsecF,gF,hdom,hinv,egF⟩
  · rw [← ew]
    intro T s x y hxy
    simpa only [Category.assoc] using haB (hH hxy)
  · have : Surjective bF := MorphismProperty.of_isPullback (P := @Surjective)
      (sc.paste_vert cF).flip (field_fpqc (IntermediateField.inclusion (nf_le_qbar F)).toRingHom).2.1
    intro x hx
    obtain ⟨v,rfl⟩ := bF.surjective x
    have hv : v ∈ U := by rw [← eu]; exact hx
    change ((bF ≫ qF) ≫ uF) v ∈ R
    rw [sc.w,Category.assoc,exF]
    exact hle hv

#print axioms GeometricPatch
#print axioms FieldPatch
#print axioms descend_geometric_patch
end
end Positive.Whole
