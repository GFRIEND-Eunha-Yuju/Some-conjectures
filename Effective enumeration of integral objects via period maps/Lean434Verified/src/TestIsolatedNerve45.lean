import TestIsolatedFibres45
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Transcendence.Curves
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Hodge Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.OrderComparison Positive.Resolved
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Frame44
open NodeCharts FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X} {f : I.obj ⟶ J.obj}
    {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    {A : Part I J f hp}
    (E : A.Arrows)

open CategoryTheory.Limits Positive.ResolutionArrows Part.Arrows

abbrev pairScheme (I : ComplexAtlas B) := pullback I.tgt I.src
abbrev oneLeg (I : ComplexAtlas B) := pullback.fst I.tgt I.src
abbrev twoLeg (I : ComplexAtlas B) := pullback.snd I.tgt I.src
abbrev mult (I : ComplexAtlas B) := I.join (oneLeg I) (twoLeg I) pullback.condition
abbrev forget : model E.T.π ⟶ I.arr := ⟨E.d,E.resolves.over⟩

/-- All three edges must lie over the specified open. The third is included
explicitly so that the second resolution is again over the indicated open. -/
abbrev goodPairs (A : Part I J f hp) : (pairScheme I).X.Opens :=
  ((oneLeg I).hom ⁻¹ᵁ A.arrowOpen ⊓ (twoLeg I).hom ⁻¹ᵁ A.arrowOpen) ⊓
    (mult I).hom ⁻¹ᵁ A.arrowOpen

/-- A projective scheme refinement of the original scheme of pairs, with
all three arrow lifts defined on the same smooth model. -/
structure PairResolution where
  M : Resolution.Model ((goodPairs A).ι ≫ (pairScheme I).π)
  p : model M.π ⟶ pairScheme I
  res : M.Resolves (goodPairs A).ι (pairScheme I).π p.hom
  dense : DenseRange (goodPairs A).ι
  onto : Surjective p.hom
  a : model M.π ⟶ model E.T.π
  b : model M.π ⟶ model E.T.π
  c : model M.π ⟶ model E.T.π
  fst : a ≫ forget E = p ≫ oneLeg I
  snd : b ≫ forget E = p ≫ twoLeg I
  mul : c ≫ forget E = p ≫ mult I

section Resolve
variable {X Y : SchFT ℂ} {U : Y.X.Opens} {N : Resolution.Model (U.ι ≫ Y.π)}
    {d : N.Y ⟶ Y.X}

/-- First dominate the two projections, then compare their common
resolution with the pullback by multiplication. -/
private theorem three_models (hd : N.Resolves U.ι Y.π d) (hU : DenseRange U.ι)
    (a b c : X ⟶ Y) [Etale a.hom] [Etale b.hom] [Etale c.hom] [IsQuasiProjective X.π] :
    let O := (a.hom ⁻¹ᵁ U ⊓ b.hom ⁻¹ᵁ U) ⊓ c.hom ⁻¹ᵁ U
    DenseRange O.ι ∧ ∃ (M : Resolution.Model (O.ι ≫ X.π)) (p : M.Y ⟶ X.X)
      (u v w : M.Y ⟶ N.Y), M.Resolves O.ι X.π p ∧ Surjective p ∧
      u ≫ d = p ≫ a.hom ∧ v ≫ d = p ≫ b.hom ∧ w ≫ d = p ≫ c.hom := by
  have : IsQuasiProjective (a.hom ≫ Y.π) := by rw [a.over]; infer_instance
  have h := resolved_endpoints hd hd hU hU a.hom b.hom
  rw [a.over] at h
  obtain ⟨hV,L,q,f,g,hq,_,hf,hg⟩ := h
  have : IsQuasiProjective (𝟙 X.X ≫ X.π) := by rw [Category.id_comp]; infer_instance
  have k := resolved_endpoints hq hd hV hU (𝟙 X.X) c.hom
  rw [Category.id_comp] at k
  obtain ⟨hO,M,p,i,j,hp,sp,hi,hj⟩ := k
  rw [Category.comp_id] at hi
  exact ⟨hO,M,p,i ≫ f,i ≫ g,j,hp,sp,by rw [Category.assoc,hf,← Category.assoc,hi],
    by rw [Category.assoc,hg,← Category.assoc,hi],hj⟩
end Resolve

theorem resolve_pairs [IsAffine B.U] : Nonempty (PairResolution E) := by
  have : IsAffineHom B.p := inferInstance
  have := isAffine_of_isAffineHom (pullback.fst B.p B.p)
  have : IsAffine B.R := isAffine_of_isAffineHom (pullback.lift B.s B.t B.over)
  have sq := SFT.pullback_hom I.tgt I.src
  have : IsAffineHom (oneLeg I).hom := MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip
    (show IsAffineHom B.s from inferInstance)
  have : IsAffine (pairScheme I).X := isAffine_of_isAffineHom (oneLeg I).hom
  have : IsQuasiProjective (pairScheme I).π := IsQuasiProjective.of_affine _
  have : Etale (oneLeg I).hom := MorphismProperty.of_isPullback (P := @Etale) sq.flip
    (show Etale B.s from inferInstance)
  have : Etale (twoLeg I).hom := MorphismProperty.of_isPullback (P := @Etale) sq
    (show Etale B.t from inferInstance)
  have : Etale ((mult I).hom ≫ B.s) := by
    rw [show (mult I).hom ≫ B.s = (oneLeg I).hom ≫ B.s from B.join_s ..]
    infer_instance
  have := Etale.of_comp (mult I).hom B.s
  obtain ⟨hO,M,p,u,v,w,hp,sp,hu,hv,hw⟩ := three_models (Y := I.arr) E.resolves E.dense
    (oneLeg I) (twoLeg I) (mult I)
  have ov (k : M.Y ⟶ E.T.Y) (l : pairScheme I ⟶ I.arr) (h : k ≫ E.d = p ≫ l.hom) :
      k ≫ E.T.π = M.π := by
    rw [← E.resolves.over,← Category.assoc,h,Category.assoc]
    exact (congrArg (p ≫ ·) l.over).trans hp.over
  exact ⟨⟨M,⟨p,hp.over⟩,hp,hO,sp,⟨u,ov u (oneLeg I) hu⟩,⟨v,ov v (twoLeg I) hv⟩,⟨w,ov w (mult I) hw⟩,
    SFT.Hom.ext hu,SFT.Hom.ext hv,SFT.Hom.ext hw⟩⟩

namespace PairResolution
variable {E : A.Arrows} (Q : PairResolution E)

abbrev downPair (x : (pairScheme I).ratPt) : Pairs I.source I.target :=
  ⟨((oneLeg I).pt x,(twoLeg I).pt x),show I.tgt.pt _ = I.src.pt _ by
     rw [← SFT.pt_comp,← SFT.pt_comp,show oneLeg I ≫ I.tgt = twoLeg I ≫ I.src from pullback.condition]⟩

theorem contPair : Continuous (downPair (I := I)) :=
  (((oneLeg I).continuous_pt s₀).prodMk ((twoLeg I).continuous_pt s₀)).subtype_mk _

/-- The analytic image of the smooth model is contained in the actual graph
closure, including over the exceptional set. -/
theorem in_graph (x : (model Q.M.π).ratPt) :
    ∃ z : E.Nerve₂, E.first z = Q.a.pt x ∧ E.second z = Q.b.pt x ∧ E.composite z = Q.c.pt x ∧
      E.forget₂ z = downPair (Q.p.pt x) := by
  let F := fun y : (model Q.M.π).ratPt ↦ (downPair (Q.p.pt y),Q.a.pt y,Q.b.pt y,Q.c.pt y)
  have cf : Continuous F := (contPair.comp (Q.p.continuous_pt s₀)).prodMk
    ((Q.a.continuous_pt s₀).prodMk ((Q.b.continuous_pt s₀).prodMk (Q.c.continuous_pt s₀)))
  have den := (analytic_resolution Q.res s₀ Q.dense).2.2.2.2.2
  have mem : F x ∈ closure {w | w.1 ∈ regularPair A ∧ E.downThree w.2 = three I w.1} := by
    refine closure_mono ?_ (image_closure_subset_closure_image cf (mem_image_of_mem F (den x)))
    rintro _ ⟨y,hy,rfl⟩
    change (Q.p.pt y).val.support ∈ range (goodPairs A).ι at hy
    rw [(goodPairs A).range_ι] at hy
    constructor
    · change ((oneLeg I).hom.pt (Q.p.pt y).val).support ∈ range A.arrowOpen.ι ∧
        ((twoLeg I).hom.pt (Q.p.pt y).val).support ∈ range A.arrowOpen.ι
      rw [A.arrowOpen.range_ι,Scheme.pt.support_pt,Scheme.pt.support_pt]
      exact hy.1
    · change ((forget E).pt (Q.a.pt y),(forget E).pt (Q.b.pt y),(forget E).pt (Q.c.pt y)) = _
      rw [← SFT.pt_comp,← SFT.pt_comp,← SFT.pt_comp,Q.fst,Q.snd,Q.mul,
        SFT.pt_comp,SFT.pt_comp,SFT.pt_comp,show (mult I).pt (Q.p.pt y) = _ from I.join_pt _ _ _ _]
  exact ⟨⟨F x,mem⟩,rfl,rfl,rfl,rfl⟩

/-- These are equalities of morphisms, not equalities only on the good locus. -/
theorem triangles : Q.a ≫ target E = Q.b ≫ source E ∧ Q.c ≫ source E = Q.a ≫ source E ∧
    Q.c ≫ target E = Q.b ≫ target E := by
  have : AlgebraicGeometry.IsReduced (model Q.M.π).X := Smooth.isReduced Q.M.π
  refine ⟨SFT.Hom.ext_ratPt _ _ ?_,SFT.Hom.ext_ratPt _ _ ?_,SFT.Hom.ext_ratPt _ _ ?_⟩ <;>
    intro x <;> obtain ⟨z,ha,hb,hc,_⟩ := Q.in_graph x <;> rw [SFT.pt_comp,SFT.pt_comp]
  · rw [← ha,← hb]; exact congrFun E.middle z
  · rw [← hc,← ha]; exact (congrFun E.start z).symm
  · rw [← hc,← hb]; exact (congrFun E.finish z).symm
end PairResolution

/-- The *whole* pullback over the original unit, not a choice of unit
section of the resolved arrow space. -/
abbrev unitSpace := pullback (forget E) I.unit
abbrev unitArrow := pullback.fst (forget E) I.unit

theorem is_unit (x : (unitSpace E).ratPt) : (unitArrow E).pt x ∈ (nerve E).units := by
  refine ⟨(pullback.snd (forget E) I.unit).pt x,?_⟩
  change I.unit.pt _ = (forget E).pt _
  rw [← SFT.pt_comp,← SFT.pt_comp,show unitArrow E ≫ forget E = _ from pullback.condition]

theorem unit_endpoint : unitArrow E ≫ target E = unitArrow E ≫ source E := by
  have : Etale (I.unit.hom ≫ B.s) := by rw [show I.unit.hom ≫ B.s = 𝟙 _ from B.unit_s]; infer_instance
  have := Etale.of_comp I.unit.hom B.s
  have : Etale (unitArrow E).hom := MorphismProperty.of_isPullback (P := @Etale)
    (SFT.pullback_hom (forget E) I.unit).flip this
  have : Smooth (model E.T.π).π := inferInstanceAs (Smooth E.T.π)
  have : Smooth (unitSpace E).π := by rw [← (unitArrow E).over]; infer_instance
  have := Smooth.isReduced (unitSpace E).π
  apply SFT.Hom.ext_ratPt
  intro x
  rw [SFT.pt_comp,SFT.pt_comp]
  exact ((nerve E).same _ (is_unit E x)).symm

#print axioms resolve_pairs
#print axioms PairResolution.triangles
#print axioms unit_endpoint
end Positive.TheoremSix.Isolated.Frame44
