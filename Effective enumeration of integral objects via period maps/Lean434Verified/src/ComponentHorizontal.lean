import ComponentCharts
import HorizontalPull

/-! # Horizontal germs on a normal component from the original complex charts

Transversality is tested on smooth parts of the original reduced branches.
The scheme-theoretic comparison of arrows supplies orbit compatibility. We
also deduce normality and affineness of the selected part of the normalization.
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

/-- Restriction of stalkwise normality along any open immersion. -/
theorem nnNormal_of_open {X Y : Scheme.{0}} (e : X ⟶ Y) [IsOpenImmersion e]
    (hn : nnNormal Y) : nnNormal X := by
  intro x
  have hb : Function.Bijective (e.mapOs x) := ConcreteCategory.bijective_of_isIso (e.stalkMap x)
  let r := RingEquiv.ofBijective (e.mapOs x) hb
  have : IsDomain (Y.Os (e x)) := (hn (e x)).1
  have : IsIntegrallyClosed (Y.Os (e x)) := (hn (e x)).2
  have : IsDomain (X.Os x) := r.symm.injective.isDomain r.symm
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv r⟩

/-- The node and its finite modification are affine over an affine atlas. -/
theorem node_affine [IsAffine D.U] (hc : IsClosedImmersion (prod.lift W.π a))
    (p : N ⟶ W) [IsFinite p.hom] : IsAffine N.X := by
  have : IsAffineHom (prod.fst : Sp ℂ ⨯ D.U ⟶ Sp ℂ) := MorphismProperty.of_isPullback
    (P := @IsAffineHom) (IsPullback.of_hasBinaryProduct' (Sp ℂ) D.U).flip inferInstance
  have : IsAffine (Sp ℂ ⨯ D.U) := isAffine_of_isAffineHom (prod.fst : Sp ℂ ⨯ D.U ⟶ Sp ℂ)
  have : IsAffine W.X := isAffine_of_isAffineHom (prod.lift W.π a)
  exact isAffine_of_isAffineHom p.hom

/-- Transfer the two commuting squares to the analytic points of the arrows. -/
theorem arrows_of_squares (J : ComplexAtlas R) (J₀ : ComplexAtlas R₀)
    (f : J.obj ⟶ J₀.obj) (b : R.R ⟶ R₀.R)
    (hs : b ≫ R₀.s = R.s ≫ f.hom) (ht : b ≫ R₀.t = R.t ≫ f.hom) :
    ∀ r, ∃ u, J₀.source u = f.pt (J.source r) ∧ J₀.target u = f.pt (J.target r) := by
  let g : J.arr ⟶ J₀.arr := ⟨b, by
    change b ≫ R₀.s ≫ J₀.base = R.s ≫ J.base
    rw [← Category.assoc, hs, Category.assoc, f.over]⟩
  intro r
  refine ⟨g.pt r, ?_, ?_⟩
  · exact congrArg (fun k : J.arr ⟶ J₀.obj => k.pt r)
      (show g ≫ J₀.src = J.src ≫ f from SFT.Hom.ext hs)
  · exact congrArg (fun k : J.arr ⟶ J₀.obj => k.pt r)
      (show g ≫ J₀.tgt = J.tgt ≫ f from SFT.Hom.ext ht)

/-- The branchwise transversality in Definition 1.2 suffices even at points
mapping to a singularity, and is required only on the original atlas. -/
theorem ChartData.of_branch_lifts (J : ComplexAtlas R) [IsAffine D.U]
    (hc : IsClosedImmersion (prod.lift W.π a)) [IsFinite p.hom] (hn : nnNormal N.X)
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
    (b : R.R ⟶ R₀.R) (hs : b ≫ R₀.s = R.s ≫ f.hom) (ht : b ≫ R₀.t = R.t ≫ f.hom)
    (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x) (orb : J₀.GermOrbits G L)
    (hol : ∀ (k : G) (z : Flag M), HolAt (fun y : Flag M ↦ k • y) z)
    (horizontal : ∀ x, (L x).BranchHorizontal)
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
  have : IsAffine N.X := node_affine hc p
  have : IsAffine R.U := isAffine_of_isAffineHom e.hom
  exact ChartData.of_component_lifts J (nnNormal_of_open e.hom hn) e hpos l tgt src c j V good
    hcov hbad hover geo J₀ f (arrows_of_squares J J₀ f b hs ht) L orb hol
    (chartHorizontal_component_of_branches f L horizontal) sections

#print axioms nnNormal_of_open
#print axioms node_affine
#print axioms arrows_of_squares
#print axioms ChartData.of_branch_lifts
end Positive.Active
end
