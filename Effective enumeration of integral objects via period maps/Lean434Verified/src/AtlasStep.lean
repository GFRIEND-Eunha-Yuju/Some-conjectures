import AtlasArc

/-! # From an atlas on the normalization to the geometric enumeration step

The period and section hypotheses concern the atlas on the coarse window.
We construct the coarse covering, the completion, the monodromy group and
its finite reductions. The uniform model inequalities remain explicit. -/
open OAI.NumberTheory.Transcendence.Analytic
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.Vojta.Geometry Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section Local
variable {S S' : Scheme.{0}} {D : Atlas S} {R : Atlas S'} {J : ComplexAtlas R}
    {W N O T Y A : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}
    {X E V G : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace V]
    [Group G] {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E} {act : G → E → E} {b : E}
    {v : V → O.ratPt} {B : Window J.source J.target X O.ratPt} {o : O.ratPt}

/-- The comparison on a closed circuit may be tested upstairs using only
arrow transport and paths of the original frames. -/
theorem comparison_of_atlas [ConnectedSpace O.X] {j : O ⟶ Y} [IsOpenImmersion j.hom]
    {ι : Type} {I : ι → Y.X.IdealSheafData} (hs : Y.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    (F : Deck f act) (eq : Equivariant f act J.source L) (hf : IsCoveringMap f)
    (h : J.Laws f L) (hv : IsCoveringMap v) (Δ : B.Comparison f L v)
    (C : Chains f J.source L b) (x : B.base ⁻¹' {o})
    {ρ : A ⟶ O} {H : Y.X.Line} {l : ℕ} (pos : ComparisonFor j ρ (AtlasArc B hf h j) H l) :
    ComparisonFor j ρ (Clean hs he (Δ.restriction F eq hf h hv C x)) H l := by
  intro Z hZ hsm hp w hw μ hμ hd hc hb
  have E : (fun c : Arc μ (Set.range j.hom)ᶜ => Clean hs he (Δ.restriction F eq hf h hv C x) c) =
      (fun c => AtlasArc B hf h j c) := by
    funext c
    exact propext ((clean_iff_arcTrivial hs he).trans ((trivial_iff_fixed F eq hf h hv Δ C x c).trans
      (atlasArc_iff B hf h hv Δ o c).symm))
  exact (congrArg (fun t : Arc μ (Set.range j.hom)ᶜ → Prop =>
    ∀ P : Split μ (Set.range j.hom)ᶜ t,
      Approximable ((logCanonical (μ.hom ≫ Y.π) P.divisor) ^ l / μ.hom.lineMap H)) E).mpr
        (pos Z w μ hd hc hb)

/-- The comparison is requested after choosing the smooth open, uniformly
in the finite coverings of that open. The sections need only detect orbits. -/
def AtlasBound (B : Window J.source J.target X O.ratPt) (hf : IsCoveringMap f)
    (h : J.Laws f L) : Prop :=
    ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
      (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
    ∀ (ι : Type) [Fintype ι] (I : ι → Y.X.IdealSheafData), Y.π.SNC I →
      (∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support) →
      ∃ (H : Y.X.Line) (_ : MixedSections Y H) (l : ℕ), 0 < l ∧
        ∀ (A : SchFT ℂ) [IrreducibleSpace A.X] (ρ : A ⟶ O)
          [IsFinite ρ.hom] [Etale ρ.hom], ComparisonFor j ρ (AtlasArc B hf h j) H l

/-- Input on the original atlas. No choice of a descended object is required. -/
inductive AtlasData (D : Atlas S) (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens) : Prop where
  | of_system {S' : Scheme.{0}} {R : Atlas S'} (J : ComplexAtlas R) [IsAffine R.U]
      (hn : ∀ z : R.U, IsDomain (R.U.Os z) ∧ IsIntegrallyClosed (R.U.Os z))
      (hsat : ∀ A : Set J.obj.ratPt, IsClopen A → (∀ r, J.source r ∈ A ↔ J.target r ∈ A) →
        A.Nonempty → A = Set.univ)
      {O T : SchFT ℂ} [IrreducibleSpace O.X] [Smooth O.π] [IsQuasiProjective O.π]
      (hd : 0 < topologicalKrullDim O.X)
      (u : T ⟶ N) (g : T ⟶ O) [IsOpenImmersion u.hom] [Surjective g.hom]
      (hu : Set.range (u ≫ p).hom ⊆ Set.range U.ι)
      (ha : HasAction D ((u ≫ p).hom ≫ a) g.hom) (d : N ⟶ J.obj)
      {X E M : Type} [TopologicalSpace X] [TopologicalSpace E]
      [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
      (B : Window J.source J.target X O.ratPt) (loc : B.LocallyLifts (d.pt ∘ u.pt) g.pt)
      {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E} {act : (M ≃ₗ[ℝ] M) → E → E}
      (F : Deck f act) (eq : Equivariant f act J.source L) (hf : IsCoveringMap f)
      (h : J.Laws f L) (sur : Function.Surjective f)
      (op : IsOpenMap B.obj) (respect : B.RespectsArrows) (inertia : B.TrivialInertia f L)
      (bound : AtlasBound B hf h) : AtlasData D p a U

theorem AtlasData.interior (r : AtlasData D p a U) : OnInterior D p a U := by
  cases r with
  | @of_system S' R J haff hn hsat O T hO hsm hp hd u g ho hg hu ha d X E M tx te
      add modl dim B loc f L act F eq hf h sur op respect inertia bound =>
    have hs : IsLocalHomeomorph J.source := HolIsoAt.isLocalHomeomorph J.src.holIsoAt_pt
    obtain ⟨V,tV,v,hv,⟨Δ⟩⟩ := B.originalDescent_of_open hf h op hs.isOpenMap
      (J.tgt.continuous_pt _) respect inertia
    have := ret_ratPt_connected O
    let o : O.ratPt := Classical.arbitrary _
    obtain ⟨y,hy⟩ := B.onto o
    let x : B.base ⁻¹' {o} := ⟨y,hy⟩
    obtain ⟨b,hb⟩ := sur (B.obj y)
    obtain ⟨⟨C⟩,fg⟩ := chains_and_fg F eq hf h sur hsat b
    refine ⟨O,hO,hsm,hp,hd,M,add,modl,dim,F.loopGroup eq b,o,Δ.restriction F eq hf h hv C x,fg,
      Or.inr (extends_of_system F eq hf h hv Δ C x hn sur hsat hu ha d loc),?_⟩
    intro Y hys hyp hi j hj hdense ι hι I hI he
    obtain ⟨H,sec,l,hl,test⟩ := bound Y j hdense ι I hI he
    refine ⟨H,sec,l,hl,?_⟩
    intro A hA ρ hfin het
    exact comparison_of_atlas hI he F eq hf h hv Δ C x (test A ρ)

end Local

variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}

/-- Residual condition on positive-dimensional saturated nodes. -/
def AtlasStep (D : Atlas (placeOpen K s).toScheme) : Prop :=
  ∀ (W : SchFT ℂ) (a : W.X ⟶ D.U),
    AlgebraicGeometry.IsReduced W.X → 0 < topologicalKrullDim W.X →
    HasAction D a W.π → IsClosedImmersion (prod.lift W.π a) →
    ∀ (U : W.X.Opens) [QuasiCompact U.ι] [IsFinite U.ι.fromNormalization],
    U = W.π.smoothLocus → IsDominant U.ι → Smooth (U.ι ≫ W.π) →
    HasAction D (U.ι ≫ a) (U.ι ≫ W.π) →
    nnNormal U.ι.normalization →
    (∃ h : pullback D.t (U.ι.fromNormalization ≫ a) ⟶ U.ι.normalization, Etale h ∧
      h ≫ U.ι.fromNormalization ≫ W.π =
        pullback.snd D.t (U.ι.fromNormalization ≫ a) ≫ U.ι.fromNormalization ≫ W.π ∧
      h ≫ U.ι.fromNormalization ≫ a = pullback.fst D.t (U.ι.fromNormalization ≫ a) ≫ D.s) →
    AtlasData D (normMap W U) a U

theorem AtlasStep.normal_tori (step : AtlasStep D) : NormalToriStep D := by
  intro W a hred hd hx hc U hq hf hu hi hs hy hn he
  exact (step W a hred hd hx hc U hu hi hs hy hn he).interior.pair

#print axioms comparison_of_atlas
#print axioms AtlasData.interior
#print axioms AtlasStep.normal_tori
end
end Positive.Active
