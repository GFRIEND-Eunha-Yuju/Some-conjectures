import ComponentCompare
import CoarseShrink

/-! # From a geometric quotient and models to the chart step

The comparison map, its finiteness and its action on arrows are consequences
of the closed embedding of the node. No choice of a coarse open, including
its smoothness, dimension and avoidance of the bad locus, is assumed.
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
variable {J₀ : ComplexAtlas R₀}

/-- The remaining estimate concerns actual restrictions of the original
    representatives to the component. It is uniform on the models of the
    covers in `RankSections`, with the same order of the quantifiers. -/
def ComponentSections (P : ScalarAtlas D J₀) (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x)
    (G H : Type) [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] (J : ComplexAtlas R) (b : R.U ⟶ D.U)
    (c : J.obj ⟶ Z) (V : R.U.Opens) : Prop :=
  ∀ (f : J.obj ⟶ J₀.obj) [IsFinite f.hom], f.hom ≫ P.u = b →
  ∀ (O : SchFT ℂ) (j : O ⟶ Z) [IsOpenImmersion j.hom] [IsDominant j.hom]
    [IrreducibleSpace O.X] [IsAffine O.X] [Smooth O.π] [IsQuasiProjective O.π],
    Set.range j.hom ⊆ Set.range c.hom → Disjoint (Set.range j.hom) (c.hom '' (V : Set R.U)ᶜ) →
    ∀ (T : SchFT ℂ) (v : T ⟶ J.obj) (g : T ⟶ O)
        [Surjective g.hom] [Etale g.hom], IsPullback v.hom g.hom c.hom j.hom →
      ∀ (B : Window J.source J.target T.ratPt O.ratPt), B.obj = v.pt → B.base = g.pt →
      ∀ (A : J.obj.ratPt → Set J.obj.ratPt) (q : J.obj.ratPt → J.obj.ratPt → Flag M),
        (∀ i, i ∈ A i) → (∀ i, IsOpen (A i)) → (∀ i, IsConnected (A i)) →
        (∀ i, A i ⊆ f.pt ⁻¹' (L (f.pt i)).dom) → (∀ i, q i = (L (f.pt i)).extend ∘ f.pt) →
        (∀ i, ChartHorizontal (A i) (q i)) → (∀ i, ChartImmersion (A i) (q i)) →
        ∀ (i₀ : J.obj.ratPt) (C : FrameCover G H (Commutant (J := J) G H A q i₀) A q
          J.source J.target J.identityPt J.composition), RankSections B C.covering C.laws

/-- Quotient and model hypotheses for one component. No condition on the
    other components or on the dimension of the coarse scheme is imposed. -/
def HasQuotientModels (P : ScalarAtlas D J₀) (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x)
    (G H : Type) [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] (J : ComplexAtlas R) (w : J.obj ⟶ W)
    (a : W.X ⟶ D.U) (U : W.X.Opens) : Prop :=
  ∃ (Z : SchFT ℂ) (_ : IsIntegral Z.X) (c : J.obj ⟶ Z) (V : R.U.Opens),
    IsDominant V.ι ∧ Etale (V.ι ≫ c.hom) ∧ Set.range (V.ι ≫ w.hom) ⊆ Set.range U.ι ∧
    R.s ≫ c.hom = R.t ≫ c.hom ∧
    (∀ (K : Type) [Field K] [IsAlgClosed K] (x y : Spec (.of K) ⟶ R.U),
      x default ∈ V → x ≫ c.hom = y ≫ c.hom →
      ∃ r : Spec (.of K) ⟶ R.R, r ≫ R.s = x ∧ r ≫ R.t = y) ∧
    ComponentSections P L G H J (w.hom ≫ a) c V

/-- Construct the chart step for a node from original-branch data and a
    geometric quotient on one saturated clopen part of its normalization. -/
theorem ChartData.of_quotient_models (P : ScalarAtlas D J₀) [IsAffine D.U]
    (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x) (orb : J₀.GermOrbits G L)
    (hol : ∀ (k : G) (z : Flag M), HolAt (fun y : Flag M ↦ k • y) z)
    (horizontal : ∀ x, (L x).BranchHorizontal)
    (J : ComplexAtlas R) (hc : IsClosedImmersion (prod.lift W.π a))
    [IsFinite p.hom] (hn : nnNormal N.X)
    (e : J.obj ⟶ N) [IsOpenImmersion e.hom] [IsClosedImmersion e.hom]
    (hpos : 0 < topologicalKrullDim R.U)
    (l : R.R ⟶ D.R) (tgt : IsPullback l R.t D.t ((e ≫ p).hom ≫ a))
    (src : R.s ≫ (e ≫ p).hom ≫ a = l ≫ D.s)
    (models : HasQuotientModels P L G H J (e ≫ p) a U) : ChartData D p a U := by
  obtain ⟨Z,hZ,c,V,hV,hEt,good,hover,geo,sections⟩ := models
  have hne : Nonempty R.U := by
    by_contra! he
    exact hpos.not_ge (topologicalKrullDim_zero_of_discreteTopology R.U)
  obtain ⟨O,j,hj,hd,hi,hf,hsm,hq,hcov,hbad⟩ := coarse_shrink_of_orbits J c V hne hover geo
  obtain ⟨f,hfin,hu,b,hs,ht,_⟩ := P.component_maps J hc e l tgt src
  exact ChartData.of_branch_lifts (H := H) J hc hn e hpos l tgt src c j V good hcov hbad
    hover geo J₀ f b hs ht L orb hol horizontal (sections f hu O j hcov hbad)

#print axioms ChartData.of_quotient_models
end Positive.Active
end
