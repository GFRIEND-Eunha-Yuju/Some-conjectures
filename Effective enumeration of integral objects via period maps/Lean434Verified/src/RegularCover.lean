import SingleModelSearch
import ArcLogCover

/-! # The actual regular cover in Proposition 4.2

For a fixed atlas system choose the monodromy on the window inside the group
of routes on the whole component. Every regular quotient has an algebraic
realization which spreads to the normalization. A common open of just one
component with a projective model of general type gives the certificate.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec
variable {S S' S₀ : Scheme.{0}} {D : Atlas S} {R : Atlas S'} {R₀ : Atlas S₀}
    {N W O Z A : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}

/-- An open in an irreducible component suffices. We do not require that
its map to the possibly disconnected cover have dense image. -/
def GeneralTypeSheet (A : SchFT ℂ) : Prop :=
  ∃ (C Y : SchFT ℂ) (_ : IrreducibleSpace C.X) (_ : Smooth Y.π)
      (_ : IsIntegral Y.X) (_ : IsProjective Y.π) (v : C ⟶ A) (w : C ⟶ Y),
    IsOpenImmersion v.hom ∧ IsOpenImmersion w.hom ∧ DenseRange w.hom ∧ Big (canonical Y.π)

/-- Positivity of the dimension follows from étaleness at the common open.
No choice of an algebraic connected component is imposed on the model. -/
theorem Whole.cover_of_sheet [Smooth O.π] [IrreducibleSpace O.X]
    (π : A ⟶ O) [Etale π.hom] (hO : 0 < topologicalKrullDim O.X)
    (d : Whole D p a U A) (h : GeneralTypeSheet A) : CoverOnNormal (D := D) W N p a U := by
  obtain ⟨C,Y,hC,hsm,hi,hp,v,w,hv,hw,hden,hbig⟩ := h
  have := Smooth.isReduced O.π
  have := isIntegral_of_irreducibleSpace_of_isReduced O.X
  have : Etale (v ≫ π).hom := inferInstanceAs (Etale (v.hom ≫ π.hom))
  have hd := (hO.trans_eq (etale_dim (v ≫ π)).symm).trans_eq (etale_dim w)
  have := d.finite
  have := d.etale
  have := d.openB
  have := d.surj
  have : IsDominant w.hom := ⟨hden⟩
  exact common_open (D := D) p a U d.q d.i d.overU d.f d.action v w hd hbig

attribute [local instance] FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT
namespace SelectedFrame

/-- Restrict the actual route group to the chosen window by descending the
frame bundle. All the choices here precede reduction to a finite group. -/
structure Restriction (F : SelectedFrame G H L f P) where
  V : Type
  [top : TopologicalSpace V]
  v : V → P.O.ratPt
  hv : IsCoveringMap v
  comparison : F.B.Comparison F.C.Z.proj F.C.act v
  o : P.O.ratPt
  x : F.B.base ⁻¹' {o}
  b : F.C.Z.TotalSpace
  based : F.C.Z.proj b = F.B.obj x.val
  chains : Chains F.C.Z.proj J.source F.C.act b
  fg : (F.C.loopGroup b).FG

variable {F : SelectedFrame G H L f P}
attribute [local instance] Restriction.top

theorem has_restriction (F : SelectedFrame G H L f P) : Nonempty F.Restriction := by
  have hs : IsLocalHomeomorph J.source := HolIsoAt.isLocalHomeomorph J.src.holIsoAt_pt
  obtain ⟨V,tV,v,hv,⟨Δ⟩⟩ := F.B.originalDescent_of_open F.C.covering F.C.laws F.op
    hs.isOpenMap (J.tgt.continuous_pt _) F.respect (F.C.trivialInertia F.B F.op F.respect)
  have := ret_ratPt_connected P.O
  let o : P.O.ratPt := Classical.arbitrary _
  obtain ⟨y,hy⟩ := F.B.onto o
  obtain ⟨b,hb⟩ := F.C.surj (F.B.obj y)
  have sat := F.B.saturatedConnected_of_dominant P.v P.dense (fun x ↦ ⟨x,congrFun F.obj x⟩)
  obtain ⟨⟨C⟩,fg⟩ := chains_and_fg F.C.deck F.C.equivariant F.C.covering F.C.laws F.C.surj sat b
  exact ⟨⟨V,v,hv,Δ,o,⟨y,hy⟩,b,hb,C,fg⟩⟩

namespace Restriction
variable (r : F.Restriction)

def monodromy : FundamentalGroup P.O.ratPt r.o →* F.C.loopGroup r.b :=
  r.comparison.restriction F.C.deck F.C.equivariant F.C.covering F.C.laws r.hv r.chains r.x

/-- Every quotient of the whole group works in the extension step, even
when its restriction to the window is not onto. -/
theorem spreads [IsAffine R.U] (hn : nnNormal R.U)
    (e : J.obj ⟶ N) [IsOpenImmersion e.hom] [IsClosedImmersion e.hom]
    {q : FiniteImage (F.C.loopGroup r.b)} {π : A ⟶ P.O} (real : Realizes r.monodromy q π) :
    Spreads (P.v ≫ e) P.g π := by
  obtain ⟨d,ed,_⟩ := component_retraction e F.i₀
  have hv : (P.v ≫ e) ≫ d = P.v := by rw [Category.assoc,ed,Category.comp_id]
  have sat := F.B.saturatedConnected_of_dominant P.v P.dense (fun x ↦ ⟨x,congrFun F.obj x⟩)
  have loc : F.B.LocallyLifts (d.pt ∘ (P.v ≫ e).pt) P.g.pt := by
    apply (F.B.locallyLifts_iff_pointwise F.op F.respect
      ((d.continuous_pt _).comp ((P.v ≫ e).continuous_pt _)) P.g.pt).mpr
    intro x
    refine ⟨x,?_,congrFun F.base x⟩
    refine (congrFun F.obj x).trans ?_
    refine (congrArg (fun r : P.T ⟶ J.obj ↦ r.pt x) hv.symm).trans ?_
    exact Subtype.ext (Scheme.pt.ext (Category.assoc x.val.hom (P.v ≫ e).hom d.hom).symm)
  exact spreads_of_system F.C.deck F.C.equivariant F.C.covering F.C.laws r.hv r.comparison
    r.chains r.x hn F.C.surj sat d loc real

/-- The remaining general type assertion on this one restricted representation.
The model may be chosen on just one sheet of just one finite quotient. -/
def HasSheet : Prop :=
  ∃ (q : FiniteImage (F.C.loopGroup r.b)) (A : SchFT ℂ) (π : A ⟶ P.O),
    Realizes r.monodromy q π ∧ GeneralTypeSheet A

theorem cover [IsAffine R.U] (hn : nnNormal R.U)
    (e : J.obj ⟶ N) [IsOpenImmersion e.hom] [IsClosedImmersion e.hom]
    (l : R.R ⟶ D.R) (tgt : IsPullback l R.t D.t ((e ≫ p).hom ≫ a))
    (src : R.s ≫ (e ≫ p).hom ≫ a = l ≫ D.s)
    (hr : range ((P.v ≫ e) ≫ p).hom ⊆ range U.ι)
    (good : r.HasSheet) : CoverOnNormal (D := D) W N p a U := by
  obtain ⟨q,A,π,real,h⟩ := good
  have : IsOpenImmersion (P.v ≫ e).hom :=
    inferInstanceAs (IsOpenImmersion (P.v.hom ≫ e.hom))
  have act : HasAction D (((P.v ≫ e) ≫ p).hom ≫ a) P.g.hom := by
    rw [Category.assoc]
    change HasAction D ((P.v.hom ≫ (e ≫ p).hom) ≫ a) P.g.hom
    rw [Category.assoc]
    exact hasAction_of_cartesian_targets _ l tgt src P.orbit.action
  obtain ⟨d⟩ := (r.spreads hn e real).whole hr act
  have := real.2.1
  exact d.cover_of_sheet π P.pos h

end Restriction
end SelectedFrame
#print axioms Whole.cover_of_sheet
#print axioms SelectedFrame.has_restriction
#print axioms SelectedFrame.Restriction.spreads
#print axioms SelectedFrame.Restriction.cover
end Positive.Active
end
