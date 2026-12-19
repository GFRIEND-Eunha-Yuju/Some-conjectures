import AtlasStep
import WindowInertia
import HiggsKernel

/-! # From pointwise orbit equality to the positive-dimensional step

The real representation, the analytic maps and their common orbits are the
input for the centralizer construction. The covers and their transport are
constructed. Existence of a suitable coarse open and the logarithmic graded
estimates on compactifications are still separate geometric hypotheses. -/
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

open Q478.Hodge Q478.Twelve.PeriodFrames
attribute [local instance] discreteGL discreteGL_spec

section
variable {S S' : Scheme.{0}} {D : Atlas S} {R : Atlas S'} {J : ComplexAtlas R}
    {W N O T : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}
    {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E}
    {B : Window J.source J.target X O.ratPt}

/-- The model input now consists of the graded contraction, its kernel estimate
and the comparison of its weight with one fixed line. -/
def GradedBound (B : Window J.source J.target X O.ratPt) (hf : IsCoveringMap f)
    (h : J.Laws f L) : Prop :=
    ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
      (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
    ∀ (ι : Type) [Fintype ι] (I : ι → Y.X.IdealSheafData), Y.π.SNC I →
      (∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support) →
      ∃ (H : Y.X.Line) (_ : MixedSections Y H) (l : ℕ), 0 < l ∧
        ∀ (A : SchFT ℂ) [IrreducibleSpace A.X] (ρ : A ⟶ O)
          [IsFinite ρ.hom] [Etale ρ.hom], GradedFor j ρ (AtlasArc B hf h j) H l

theorem GradedBound.bound {hf : IsCoveringMap f} {h : J.Laws f L}
    (r : GradedBound B hf h) : AtlasBound B hf h := by
  intro Y hsm hp hi j hj hd ι hι I hs he
  obtain ⟨H,sec,l,hl,q⟩ := r Y j hd ι I hs he
  exact ⟨H,sec,l,hl,fun A _ ρ _ _ => comparison_of_graded (q A ρ)⟩

/-- Common coordinate space of the local system, without an independent
choice of its rank. -/
abbrev Commutant (G V : Type) [Group G] [AddCommGroup V] [Module ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V]
    {P I : Type} [MulAction G P] (A : I → Set J.obj.ratPt) (g : I → J.obj.ratPt → P) (i : I) :=
  ↥(centralSpace ℝ V (chartFixers G ((A i).domRestrict (g i))))

/-- Local lifts on an affine normal atlas, with pointwise orbit agreement.
We ask for a graded estimate on the resulting centralizer system only.
There is no input of transition functions, a cocycle, or an inertia proof. -/
inductive ChartData (D : Atlas S) (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens) : Prop where
  | of_orbit {S' : Scheme.{0}} {R : Atlas S'} (J : ComplexAtlas R) [IsAffine R.U]
      (hn : ∀ z : R.U, IsDomain (R.U.Os z) ∧ IsIntegrallyClosed (R.U.Os z))
      (hsat : ∀ A : Set J.obj.ratPt, IsClopen A → (∀ r, J.source r ∈ A ↔ J.target r ∈ A) →
        A.Nonempty → A = Set.univ)
      {O T : SchFT ℂ} [IrreducibleSpace O.X] [Smooth O.π] [IsQuasiProjective O.π]
      (hd : 0 < topologicalKrullDim O.X)
      (u : T ⟶ N) (g : T ⟶ O) [IsOpenImmersion u.hom] [Surjective g.hom]
      (hu : Set.range (u ≫ p).hom ⊆ Set.range U.ι)
      (ha : HasAction D ((u ≫ p).hom ≫ a) g.hom) (d : N ⟶ J.obj)
      {X : Type} [TopologicalSpace X] (B : Window J.source J.target X O.ratPt)
      (loc : B.LocallyLifts (d.pt ∘ u.pt) g.pt) (op : IsOpenMap B.obj) (respect : B.RespectsArrows)
      {I G P V : Type} [Group G] [Countable G] [MulAction G P]
      [TopologicalSpace P] [Plots P] [T2Space P] [AddCommGroup V] [Module ℝ V]
      [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
      (A : I → Set J.obj.ratPt) (q : I → J.obj.ratPt → P) (i₀ : I)
      (hz : LocallyHolSeparated P) (ho : ∀ i, IsOpen (A i)) (hconn : ∀ i, IsConnected (A i))
      (hA : ∀ x, ∃ i, x ∈ A i) (hs : ∀ (k : G) (z : P), HolAt (fun y : P => k • y) z)
      (hh : ∀ i, ∀ y, HolAt ((A i).domRestrict (q i)) y)
      (orb : ∀ i j r, J.source r ∈ A i → J.target r ∈ A j →
        ∃ k : G, k • q i (J.source r) = q j (J.target r))
      (bound : ∀ C : FrameCover G V (Commutant (J := J) G V A q i₀) A q
        J.source J.target J.identityPt J.composition, GradedBound B C.covering C.laws) :
      ChartData D p a U

theorem ChartData.atlas (r : ChartData D p a U) : AtlasData D p a U := by
  cases r with
  | @of_orbit S' R J aff hn hsat O T hO hsm hp hd u g hou hg hu ha d X tx B loc op respect
      I G P V grp cnt act tp pl t2 add modl dim mul comm A q i₀ hz ho hconn hA hs hh orb bound =>
    have H := J.charts_of_orbit hz hn ho hconn hs hh orb
    obtain ⟨C,_⟩ := J.originalDescent_of_connected_charts (E := V) H hconn hA hsat i₀ B op respect
    exact AtlasData.of_system J hn hsat hd u g hu ha d B loc C.deck C.equivariant C.covering
      C.laws C.surj op respect (C.trivialInertia B op respect) (bound C).bound

end

variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}

/-- Residual condition on positive-dimensional saturated nodes. -/
def ChartStep (D : Atlas (placeOpen K s).toScheme) : Prop :=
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
    ChartData D (normMap W U) a U

theorem ChartStep.atlas (step : ChartStep D) : AtlasStep D := by
  intro W a hred hd hx hc U hq hf hu hi hs hy hn he
  exact (step W a hred hd hx hc U hu hi hs hy hn he).atlas

#print axioms GradedBound.bound
#print axioms ChartData.atlas
#print axioms ChartStep.atlas
end
end Positive.Active
