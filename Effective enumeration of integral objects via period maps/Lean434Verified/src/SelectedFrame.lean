import FiniteModelWindow

/-! # One centralizer system on a finite affine quotient

The frame system, including its actual period charts, is constructed before
any compactification or positivity hypothesis. Only estimates for one such
system enter the step on a normalized component.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec
variable {S S' S₀ : Scheme.{0}} {D : Atlas S} {R : Atlas S'} {R₀ : Atlas S₀}
    {N W O Z : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H]
variable {T : SchFT ℂ} {J₀ : ComplexAtlas R₀} {σ : Sp ℂ ⟶ S}

/-- A smooth affine quotient and its finite étale chart inside the atlas. -/
structure FinitePatch (J : ComplexAtlas R) where
  O : SchFT ℂ
  T : SchFT ℂ
  v : T ⟶ J.obj
  g : T ⟶ O
  [ne : Nonempty T.X]
  [inc : IsOpenImmersion v.hom]
  [onto : Surjective g.hom]
  [et : Etale g.hom]
  [sm : Smooth O.π]
  [qp : IsQuasiProjective O.π]
  orbit : LocalOrbit J v g
  [fin : IsFinite g.hom]
  dense : DenseRange v.hom
  [irr : IrreducibleSpace O.X]
  [aff : IsAffine O.X]
  [smT : Smooth T.π]
  [affT : IsAffine T.X]
  pos : 0 < topologicalKrullDim O.X

namespace FinitePatch
attribute [local instance] ne inc onto et sm qp fin irr aff smT affT

/-- The requested open in the atlas need only be dense. -/
theorem exists_in {R : Atlas (Sp ℂ)} [GroupoidLaws R] (J : ComplexAtlas R)
    (hp : J.base = R.p) [IsAffine R.U] (hn : nnNormal R.U) (hc : SaturatedConnected J)
    (hd : 0 < topologicalKrullDim R.U) (V : R.U.Opens) (hdense : Dense (V : Set R.U)) :
    ∃ P : FinitePatch J, range P.v.hom ⊆ (V : Set R.U) := by
  obtain ⟨O,T,v,g,hT,hv,hg,he,hs,hq,sub,Q,hf,dv,hi,ha,hsT,haT⟩ :=
    FiniteModelWindow.exists_window hp hn hc V hdense
  have : LocallyQuasiFinite g.hom :=
    Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified g.hom
  exact ⟨⟨O,T,v,g,Q,dv,
    coarse_positive_dimension v g dv hd⟩,sub⟩

end FinitePatch
attribute [local instance] FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT
variable {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}

/-- All charts come from the specified germs via the same finite comparison.
No condition on logarithmic extensions or section growth occurs here. -/
structure SelectedFrame (G H : Type) [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x)
    (f : J.obj ⟶ J₀.obj) (P : FinitePatch J) where
  B : Window J.source J.target P.T.ratPt P.O.ratPt
  obj : B.obj = P.v.pt
  base : B.base = P.g.pt
  op : IsOpenMap B.obj
  respect : B.RespectsArrows
  A : J.obj.ratPt → Set J.obj.ratPt
  q : J.obj.ratPt → J.obj.ratPt → Flag M
  mem : ∀ i, i ∈ A i
  opened : ∀ i, IsOpen (A i)
  connected : ∀ i, IsConnected (A i)
  sub : ∀ i, A i ⊆ f.pt ⁻¹' (L (f.pt i)).dom
  eq : ∀ i, q i = (L (f.pt i)).extend ∘ f.pt
  horizontal : ∀ i, ChartHorizontal (A i) (q i)
  immersion : ∀ i, ChartImmersion (A i) (q i)
  discrete : ∀ i p, IsDiscrete (A i ∩ q i ⁻¹' {p})
  period : P.O.ratPt → Quotient (MulAction.orbitRel G (Flag M))
  lift : ∀ i y, B.obj y ∈ A i → Quotient.mk _ (q i (B.obj y)) = period (B.base y)
  i₀ : J.obj.ratPt
  C : FrameCover G H (Commutant (J := J) G H A q i₀) A q
    J.source J.target J.identityPt J.composition

namespace SelectedFrame

theorem exists_of_comparison [IsAffine R.U] (hn : nnNormal R.U)
    (hd : 0 < topologicalKrullDim R.U) (P : FinitePatch J)
    (f : J.obj ⟶ J₀.obj) [IsFinite f.hom] (b : R.R ⟶ R₀.R)
    (hs : b ≫ R₀.s = R.s ≫ f.hom) (ht : b ≫ R₀.t = R.t ≫ f.hom)
    (orb : J₀.GermOrbits G L)
    (hol : ∀ (k : G) (z : Flag M), HolAt (fun y : Flag M ↦ k • y) z)
    (horizontal : ∀ x, (L x).BranchHorizontal) : Nonempty (SelectedFrame G H L f P) := by
  obtain ⟨B,hob,hba,op,respect⟩ := P.orbit.window
  have sat := B.saturatedConnected_of_dominant P.v P.dense (fun x ↦ ⟨x,congrFun hob x⟩)
  have arrows := arrows_of_squares J J₀ f b hs ht
  have hor := chartHorizontal_component_of_branches f L horizontal
  obtain ⟨i₀⟩ := ratPt_of_dim_pos J.obj hd
  let K := fun i ↦ LiftGerm.pullbackFinite f i (L (f.pt i))
  have ok : J.GermOrbits G K := orb.pullbackFinite f arrows
  have hh (i : J.obj.ratPt) : ChartHorizontal (K i).dom (K i).extend := by
    dsimp only [K]
    rw [LiftGerm.extend_pullbackFinite]
    exact hor i
  obtain ⟨A,q,φ,hz,ho,hc,cov,hq,lift,_,mem,disc,_,hzq,imm,comp,actual⟩ :=
    J.periodWindowCharts_of_germs (G := G) (M := M) B i₀ (fun i k ↦ k = K i)
      (fun i ↦ ⟨K i,rfl,hh i⟩) (by rintro i j _ _ rfl rfl; exact ok i j)
  obtain ⟨C,_⟩ := J.originalDescent_of_orbit (E := H) hz hn ho hc cov hol hq comp sat i₀ B op respect
  refine ⟨⟨B,hob,hba,op,respect,A,q,mem,ho,hc,?_,?_,hzq,imm,disc,φ,lift,i₀,C⟩⟩
  · intro i
    obtain ⟨_,rfl,hsub,_⟩ := actual i
    exact hsub
  · intro i
    obtain ⟨_,rfl,_,he⟩ := actual i
    exact he.trans (LiftGerm.extend_pullbackFinite ..)

/-- The old uniform estimate implies the estimate for this one frame. -/
theorem sections (F : SelectedFrame G H L f P) (h : LocalSections G H L J f P.v P.g) :
    RankSections F.B F.C.covering F.C.laws :=
  h F.B F.obj F.base F.A F.q F.mem F.opened F.connected F.sub F.eq F.horizontal F.immersion F.i₀ F.C

/-- One frame with the bound suffices. We retain its centralizer covering
throughout the finite quotient and extension argument. -/
theorem atlas [IsAffine R.U] (hn : nnNormal R.U)
    (e : J.obj ⟶ N) [IsOpenImmersion e.hom] [IsClosedImmersion e.hom]
    (l : R.R ⟶ D.R) (tgt : IsPullback l R.t D.t ((e ≫ p).hom ≫ a))
    (src : R.s ≫ (e ≫ p).hom ≫ a = l ≫ D.s)
    (hr : range ((P.v ≫ e) ≫ p).hom ⊆ range U.ι)
    (F : SelectedFrame G H L f P) (sec : RankSections F.B F.C.covering F.C.laws) :
    AtlasData D p a U := by
  have : IsOpenImmersion (P.v ≫ e).hom :=
    inferInstanceAs (IsOpenImmersion (P.v.hom ≫ e.hom))
  have act : HasAction D (((P.v ≫ e) ≫ p).hom ≫ a) P.g.hom := by
    rw [Category.assoc]
    change HasAction D ((P.v.hom ≫ (e ≫ p).hom) ≫ a) P.g.hom
    rw [Category.assoc]
    exact hasAction_of_cartesian_targets _ l tgt src P.orbit.action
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
  exact AtlasData.of_system J hn sat P.pos (P.v ≫ e) P.g hr act d F.B loc F.C.deck
    F.C.equivariant F.C.covering F.C.laws F.C.surj F.op F.respect
    (F.C.trivialInertia F.B F.op F.respect) ((ModelTests.of_rank_sections sec).graded P.pos).bound

end SelectedFrame
#print axioms FinitePatch.exists_in
#print axioms SelectedFrame.exists_of_comparison
#print axioms SelectedFrame.atlas
end Positive.Active
end
