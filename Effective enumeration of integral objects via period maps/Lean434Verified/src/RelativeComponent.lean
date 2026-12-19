import LocalOrbit
import RelativeDiagonal
import ReducedGerms
import PlaceFiber

/-! # From the chosen complex fibre to an arithmetic chart step

We work on the actual fibre over one embedding, allow nilpotents before
reduction, and only use a geometric quotient on an open of the selected part.
The remaining model estimate is stated on the chosen representatives.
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

/-- A logarithmic estimate only for the immersed charts pulled back via `f`,
for the given open `v` and its quotient `g`. -/
def LocalSections (G H : Type) [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x)
    (J : ComplexAtlas R) (f : J.obj ⟶ J₀.obj) (v : T ⟶ J.obj) (g : T ⟶ O) : Prop :=
      ∀ (B : Window J.source J.target T.ratPt O.ratPt), B.obj = v.pt → B.base = g.pt →
      ∀ (A : J.obj.ratPt → Set J.obj.ratPt) (q : J.obj.ratPt → J.obj.ratPt → Flag M),
        (∀ i, i ∈ A i) → (∀ i, IsOpen (A i)) → (∀ i, IsConnected (A i)) →
        (∀ i, A i ⊆ f.pt ⁻¹' (L (f.pt i)).dom) → (∀ i, q i = (L (f.pt i)).extend ∘ f.pt) →
        (∀ i, ChartHorizontal (A i) (q i)) → (∀ i, ChartImmersion (A i) (q i)) →
        ∀ (i₀ : J.obj.ratPt) (C : FrameCover G H (Commutant (J := J) G H A q i₀) A q
          J.source J.target J.identityPt J.composition), RankSections B C.covering C.laws

/-- Construct the chart data from a local geometric quotient. Neither an
ambient coarse scheme nor a presentation of the other components is used. -/
theorem ChartData.of_local_orbit (J : ComplexAtlas R) [IsAffine R.U]
    (hn : nnNormal R.U) (hc : SaturatedConnected J)
    [Smooth O.π] [IsQuasiProjective O.π]
    (e : J.obj ⟶ N) [IsOpenImmersion e.hom] [IsClosedImmersion e.hom]
    (hpos : 0 < topologicalKrullDim R.U)
    (l : R.R ⟶ D.R) (tgt : IsPullback l R.t D.t ((e ≫ p).hom ≫ a))
    (src : R.s ≫ (e ≫ p).hom ≫ a = l ≫ D.s)
    (v : T ⟶ J.obj) (g : T ⟶ O) [Nonempty T.X] [IsOpenImmersion v.hom]
    [Surjective g.hom] [Etale g.hom] (Q : LocalOrbit J v g)
    (hr : range ((v ≫ e) ≫ p).hom ⊆ range U.ι)
    (J₀ : ComplexAtlas R₀) (f : J.obj ⟶ J₀.obj) [IsFinite f.hom]
    (b : R.R ⟶ R₀.R) (hs : b ≫ R₀.s = R.s ≫ f.hom) (ht : b ≫ R₀.t = R.t ≫ f.hom)
    (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x) (orb : J₀.GermOrbits G L)
    (hol : ∀ (k : G) (z : Flag M), HolAt (fun y : Flag M ↦ k • y) z)
    (horizontal : ∀ x, (L x).BranchHorizontal)
    (sections : LocalSections G H L J f v g) : ChartData D p a U := by
  have hO := Q.irreducible hc hn
  have hdv := Q.dense hc hn
  have : LocallyQuasiFinite g.hom :=
    Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified g.hom
  have hd := coarse_positive_dimension v g hdv hpos
  have : IsOpenImmersion (v ≫ e).hom := inferInstanceAs (IsOpenImmersion (v.hom ≫ e.hom))
  have act : HasAction D (((v ≫ e) ≫ p).hom ≫ a) g.hom := by
    rw [Category.assoc]
    change HasAction D ((v.hom ≫ (e ≫ p).hom) ≫ a) g.hom
    rw [Category.assoc]
    exact hasAction_of_cartesian_targets _ l tgt src Q.action
  obtain ⟨B,hob,hba,op,respect⟩ := Q.window
  have arrows := arrows_of_squares J J₀ f b hs ht
  have hor := chartHorizontal_component_of_branches f L horizontal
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
    (sections B hob hba A q mem ho hc sub eq hzq imm i₀ C)).graded hd

/-- Explicitly keep the chosen embedding in the inductive search. -/
abbrev ChartStepAt (D : Atlas S) (σ : Sp ℂ ⟶ S) :=
  PlaceFiber.StepAt D σ (fun _ _ p a U => ChartData D p a U)

theorem ChartStepAt.normal (h : ChartStepAt D σ) : PlaceFiber.NormalStepAt D σ :=
  PlaceFiber.StepAt.map h fun _ _ _ _ _ _ q => q.atlas.interior.pair.cover

#print axioms ChartData.of_local_orbit
#print axioms ChartStepAt.normal
end Positive.Active
end
