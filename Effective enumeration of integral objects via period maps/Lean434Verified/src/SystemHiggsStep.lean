import NormalToriStep
import SystemArc
import HiggsCriterion

/-! # A criterion on the original frame covering (§4.2–4.3)

The geometric hypotheses concern the original local system, one smooth
compactification and logarithmic Higgs data. Neither a finite quotient nor a
choice of a monodromy representation is included in the hypotheses. -/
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

/-- Independently of all connecting chains, Higgs data on the reduced
nontrivial boundary give the comparison for the selected subgroup. -/
theorem comparison_of_frames [ConnectedSpace O.X] {j : O ⟶ Y} [IsOpenImmersion j.hom]
    {ι : Type} {I : ι → Y.X.IdealSheafData} (hs : Y.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    (F : Deck f act) (eq : Equivariant f act J.source L) (hf : IsCoveringMap f)
    (h : J.Laws f L) (hv : IsCoveringMap v) (Δ : B.Comparison f L v)
    (C : Chains f J.source L b) (x : B.base ⁻¹' {o})
    {ρ : A ⟶ O} {H : Y.X.Line} {l : ℕ} (pos : HiggsFor j ρ (FixedArc j o hv) H l) :
    ComparisonFor j ρ (Clean hs he (Δ.restriction F eq hf h hv C x)) H l := by
  intro Z hZ hsm hp w hw μ hμ hd hc hb
  have E : (fun c : Arc μ (Set.range j.hom)ᶜ => Clean hs he (Δ.restriction F eq hf h hv C x) c) =
      (fun c => FixedArc j o hv c) := by
    funext c
    exact propext ((clean_iff_arcTrivial hs he).trans (trivial_iff_fixed F eq hf h hv Δ C x c))
  have hp' := comparison_of_higgs pos Z w μ hd hc hb
  exact (congrArg (fun t : Arc μ (Set.range j.hom)ᶜ → Prop =>
    ∀ P : Split μ (Set.range j.hom)ᶜ t,
      Approximable ((logCanonical (μ.hom ≫ Y.π) P.divisor) ^ l / μ.hom.lineMap H)) E).mpr hp'

/-- A single big line with a uniform comparison exponent on the compactification
of the interior. The tests are allowed to vary with the model and divisor. -/
def FramePositivity (O : SchFT ℂ) (o : O.ratPt) {v : V → O.ratPt} (hv : IsCoveringMap v) : Prop :=
  ∃ (Y : SchFT ℂ) (_ : Smooth Y.π) (_ : IsProjective Y.π) (_ : IsIntegral Y.X)
    (j : O ⟶ Y) (_ : IsOpenImmersion j.hom) (ι : Type) (_ : Fintype ι)
    (I : ι → Y.X.IdealSheafData) (_ : Y.π.SNC I)
    (_ : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support),
    0 < topologicalKrullDim Y.X ∧
    ∃ (H : Y.X.Line) (_ : Big H) (l : ℕ), 0 < l ∧
      ∀ (A : SchFT ℂ) [IrreducibleSpace A.X] (ρ : A ⟶ O)
        [IsFinite ρ.hom] [Etale ρ.hom], HiggsFor j ρ (FixedArc j o hv) H l

/-- Geometric input on the normalization, before selecting a group, a system
of paths, an integer for reduction or any finite cover. -/
inductive FrameData (D : Atlas S) (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens) : Prop where
  | of_system {S' : Scheme.{0}} {R : Atlas S'} (J : ComplexAtlas R) [IsAffine R.U]
      (hn : ∀ z : R.U, IsDomain (R.U.Os z) ∧ IsIntegrallyClosed (R.U.Os z))
      (hsat : ∀ A : Set J.obj.ratPt, IsClopen A → (∀ r, J.source r ∈ A ↔ J.target r ∈ A) →
        A.Nonempty → A = Set.univ)
      {O T : SchFT ℂ} [ConnectedSpace O.X] [Smooth O.π] (o : O.ratPt)
      (u : T ⟶ N) (g : T ⟶ O) [IsOpenImmersion u.hom] [Surjective g.hom]
      (hu : Set.range (u ≫ p).hom ⊆ Set.range U.ι)
      (ha : HasAction D ((u ≫ p).hom ≫ a) g.hom) (d : N ⟶ J.obj)
      {X E V M : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace V]
      [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
      (B : Window J.source J.target X O.ratPt) (loc : B.LocallyLifts (d.pt ∘ u.pt) g.pt)
      {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E} {act : (M ≃ₗ[ℝ] M) → E → E}
      (F : Deck f act) (eq : Equivariant f act J.source L) (hf : IsCoveringMap f)
      (h : J.Laws f L) (sur : Function.Surjective f)
      {v : V → O.ratPt} (hv : IsCoveringMap v) (Δ : B.Comparison f L v)
      (pos : FramePositivity O o hv) : FrameData D p a U

theorem FrameData.pair (r : FrameData D p a U) : OnPair D p a U := by
  cases r with
  | @of_system S' R J haff hn hsat O T hO hsm o u g ho hg hu ha d X E V M tx te tv
      add modl dim B loc f L act F eq hf h sur v hv Δ pos =>
    obtain ⟨y,hy⟩ := B.onto o
    let x : B.base ⁻¹' {o} := ⟨y,hy⟩
    obtain ⟨b,hb⟩ := sur (B.obj y)
    obtain ⟨⟨C⟩,fg⟩ := chains_and_fg F eq hf h sur hsat b
    obtain ⟨Y,hys,hp,hi,j,hj,ι,hι,I,hs,he,hd,H,big,l,hl,test⟩ := pos
    refine ⟨O,hsm,M,add,modl,dim,F.loopGroup eq b,o,Δ.restriction F eq hf h hv C x,fg,
      Or.inr (extends_of_system F eq hf h hv Δ C x hn sur hsat hu ha d loc),
      Y,hys,hp,hi,j,hj,ι,hι,I,hs,he,hd,H,big,l,hl,?_⟩
    intro A hA ρ hfin het
    exact comparison_of_frames hs he F eq hf h hv Δ C x (test A ρ)
end Local

variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}

/-- Residual condition on positive-dimensional saturated nodes. -/
def FrameStep (D : Atlas (placeOpen K s).toScheme) : Prop :=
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
    FrameData D (normMap W U) a U

theorem FrameStep.normal_tori (step : FrameStep D) : NormalToriStep D := by
  intro W a hred hd hx hc U hq hf hu hi hs hy hn he
  exact (step W a hred hd hx hc U hu hi hs hy hn he).pair

#print axioms comparison_of_frames
#print axioms FrameData.pair
#print axioms FrameStep.normal_tori
end
end Positive.Active
