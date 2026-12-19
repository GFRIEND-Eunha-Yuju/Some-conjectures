import ComponentCoarse
import WindowGerms
import HiggsUniform

/-! # Period charts on a saturated component of a normalization

The chosen component does not need to exhaust the normalization. The period
representatives are given downstairs. Only the differential condition is
needed on the pullbacks. The last hypothesis concerns logarithmic models
of the actual immersed charts. No bound, cover, descent or window is supplied.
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

/-- Positive dimension suffices to choose a complex point in the selected component. -/
theorem ratPt_of_dim_pos (X : SchFT ℂ) (hd : 0 < topologicalKrullDim X.X) :
    Nonempty X.ratPt := by
  have : Nonempty X.X := by
    by_contra! he
    exact hd.not_ge (topologicalKrullDim_zero_of_discreteTopology X.X)
  obtain ⟨x,_⟩ := SFT.exists_ratPt_mem (X := X) (Set.univ_nonempty (α := X.X))
    isOpen_univ.isLocallyClosed
  exact ⟨x⟩

/-- Restrict the local representatives along a finite morphism and construct
all compatible immersed charts on a coarse open of a clopen component. -/
theorem ChartData.of_component_lifts (J : ComplexAtlas R) [IsAffine R.U]
    (hn : ∀ z : R.U, IsDomain (R.U.Os z) ∧ IsIntegrallyClosed (R.U.Os z))
    [IrreducibleSpace O.X] [Smooth O.π] [IsQuasiProjective O.π]
    (e : J.obj ⟶ N) [IsOpenImmersion e.hom] [IsClosedImmersion e.hom]
    (hpos : 0 < topologicalKrullDim R.U)
    (l : R.R ⟶ D.R) (tgt : IsPullback l R.t D.t ((e ≫ p).hom ≫ a))
    (src : R.s ≫ (e ≫ p).hom ≫ a = l ≫ D.s)
    (c : J.obj ⟶ Z) (j : O ⟶ Z) [IsOpenImmersion j.hom] [IsDominant j.hom]
    (V : R.U.Opens) [IsDominant V.ι] [Etale (V.ι ≫ c.hom)]
    (good : Set.range (V.ι ≫ (e ≫ p).hom) ⊆ Set.range U.ι)
    (hcov : Set.range j.hom ⊆ Set.range c.hom)
    (hbad : Disjoint (Set.range j.hom) (c.hom '' (V : Set R.U)ᶜ))
    (hover : R.s ≫ c.hom = R.t ≫ c.hom)
    (geo : ∀ (L : Type) [Field L] [IsAlgClosed L] (x y : Spec (.of L) ⟶ R.U),
      x default ∈ V → x ≫ c.hom = y ≫ c.hom →
      ∃ r : Spec (.of L) ⟶ R.R, r ≫ R.s = x ∧ r ≫ R.t = y)
    (J₀ : ComplexAtlas R₀) (f : J.obj ⟶ J₀.obj) [IsFinite f.hom]
    (arrows : ∀ r, ∃ b, J₀.source b = f.pt (J.source r) ∧ J₀.target b = f.pt (J.target r))
    (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x) (orb : J₀.GermOrbits G L)
    (hol : ∀ (k : G) (z : Flag M), HolAt (fun y : Flag M ↦ k • y) z)
    (hor : ∀ i, ChartHorizontal (f.pt ⁻¹' (L (f.pt i)).dom) ((L (f.pt i)).extend ∘ f.pt))
    (sections : ∀ (T : SchFT ℂ) (v : T ⟶ J.obj) (g : T ⟶ O)
        [Surjective g.hom] [Etale g.hom], IsPullback v.hom g.hom c.hom j.hom →
      ∀ (B : Window J.source J.target T.ratPt O.ratPt), B.obj = v.pt → B.base = g.pt →
      ∀ (A : J.obj.ratPt → Set J.obj.ratPt) (q : J.obj.ratPt → J.obj.ratPt → Flag M),
        (∀ i, i ∈ A i) → (∀ i, IsOpen (A i)) → (∀ i, IsConnected (A i)) →
        (∀ i, A i ⊆ f.pt ⁻¹' (L (f.pt i)).dom) → (∀ i, q i = (L (f.pt i)).extend ∘ f.pt) →
        (∀ i, ChartHorizontal (A i) (q i)) → (∀ i, ChartImmersion (A i) (q i)) →
        ∀ (i₀ : J.obj.ratPt) (C : FrameCover G H (Commutant (J := J) G H A q i₀) A q
          J.source J.target J.identityPt J.composition), RankSections B C.covering C.laws) :
    ChartData D p a U := by
  obtain ⟨hd,T,v,g,pb,hu,hg,het,hdv,hr,act,B,hob,hba,op,respect⟩ :=
    component_coarse J e hpos l tgt src c j V good hcov hbad hover geo
  obtain ⟨i₀⟩ := ratPt_of_dim_pos J.obj hpos
  obtain ⟨d,ed,_⟩ := component_retraction e i₀
  have hv : (v ≫ e) ≫ d = v := by rw [Category.assoc,ed,Category.comp_id]
  have pts (x : T.ratPt) : ∃ y, B.obj y = ((v ≫ e) ≫ d).pt x ∧ B.base y = g.pt x := by
    rw [hv]
    exact ⟨x,congrFun hob x,congrFun hba x⟩
  let K := fun i ↦ LiftGerm.pullbackFinite f i (L (f.pt i))
  have ok : J.GermOrbits G K := orb.pullbackFinite f arrows
  have hh (i : J.obj.ratPt) : ChartHorizontal (K i).dom (K i).extend := by
    dsimp only [K]
    rw [LiftGerm.extend_pullbackFinite]
    exact hor i
  obtain ⟨A,q,φ,hz,ho,hc,cov,hq,lift,_,mem,_,_,hzq,imm,_,actual⟩ :=
    J.periodWindowCharts_of_germs (G := G) (M := M) B i₀ (fun i k ↦ k = K i)
      (fun i ↦ ⟨K i,rfl,hh i⟩) (by rintro i j _ _ rfl rfl; exact ok i j)
  have sub (i) : A i ⊆ f.pt ⁻¹' (L (f.pt i)).dom := by
    obtain ⟨_,rfl,hsub,_⟩ := actual i
    exact hsub
  have eq (i) : q i = (L (f.pt i)).extend ∘ f.pt := by
    obtain ⟨_,rfl,_,he⟩ := actual i
    exact he.trans (LiftGerm.extend_pullbackFinite ..)
  refine ChartData.of_window_points (V := H) J hn hd (v ≫ e) g hr act d (by rwa [hv])
    B op respect pts A q i₀ hz ho hc cov hol hq φ lift ?_
  intro C
  exact (ModelTests.of_rank_sections
    (sections T v g pb B hob hba A q mem ho hc sub eq hzq imm i₀ C)).graded hd

#print axioms ratPt_of_dim_pos
#print axioms ChartData.of_component_lifts
end Positive.Active
end
