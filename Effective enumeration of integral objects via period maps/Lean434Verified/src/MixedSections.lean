import LocalRatios
import DivisorArc
import BoundaryDetection

/-! # From locally defined ratios and boundary comparison to the normalized step

Each ratio has its own domain. A nonzero reference section follows from the
orbit test in positive dimension. For the boundary we use actual arcs in the
analytification, without supplying any numerical contact order or centre.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter Topology OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia
open OAI.NumberTheory.Transcendence.Analytic
namespace Positive
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

structure MixedSections (X : SchFT ℂ) (L : X.X.Line) where
  I : Type
  d : I → ℕ
  pos : ∀ i, 0 < d i
  s : I → X.X.Raw
  t : I → X.X.Raw
  den : ∀ i, (L ^ d i).Reg (s i)
  num : ∀ i, (L ^ d i).Reg (t i)
  chart : (Fin (dim X.X) → ℂ) → X.X.pt ℂ
  V : Set (Fin (dim X.X) → ℂ)
  op : IsOpen V
  ne : V.Nonempty
  dim_pos : 0 < dim X.X
  base : ∀ y ∈ V, X.π.pt (chart y) = Sp.pt (RingHom.id ℂ)
  hol : HolOn chart V
  P : Type
  [metric : MetricSpace P]
  G : Type
  [group : Group G]
  [small : Countable G]
  [action : MulAction G P]
  lift : (Fin (dim X.X) → ℂ) → P
  cont : ContinuousOn lift V
  discrete : ∀ x ∈ V, ∀ᶠ y in 𝓝 x, lift y = lift x → y = x
  comparison : ∀ x ∈ V, ∀ y ∈ V,
    (∀ i, (chart y).eval (s i) = 0 ↔ (chart x).eval (s i) = 0) →
    (∀ i, (chart x).eval (s i) ≠ 0 →
      (chart y).eval (t i) / (chart y).eval (s i) = (chart x).eval (t i) / (chart x).eval (s i)) →
    ∃ a : G, a • lift x = lift y

namespace MixedSections
variable {X : SchFT ℂ} {L : X.X.Line} (H : MixedSections X L)

theorem reference : ∃ i, ∃ x ∈ H.V, (H.chart x).eval (H.s i) ≠ 0 := by
  let := H.metric
  let := H.group
  let := H.small
  let := H.action
  by_contra! h
  obtain ⟨x,hx⟩ := H.ne
  let g : (Fin (dim X.X) → ℂ) → Empty → ℂ := fun _ _ => 0
  have hh : Light.At g x := Light.of_orbits (G := H.G) H.op hx H.lift H.cont H.discrete
    (fun y hy _ => H.comparison x hx y hy (fun i => iff_of_true (h i y hy) (h i x hx))
      (fun i hi => (hi (h i x hx)).elim))
  have hz := Light.line_zero_family (v := (fun _ => (1 : ℂ)))
    (Eventually.of_forall fun _ i => nomatch i) hh
  exact one_ne_zero (congrFun hz ⟨0,H.dim_pos⟩)

include H in
theorem big [IsIntegral X.X] [IsProper X.π] : Big L := by
  let := H.metric
  let := H.group
  let := H.small
  let := H.action
  obtain ⟨i,hi⟩ := H.reference
  exact big_from_local_ratios_of_holOn (G := H.G) X.π L H.d H.pos H.s H.t H.den H.num
    (H.d i) (H.pos i) (H.s i) (H.den i) H.chart (by rw [Module.finrank_pi, Fintype.card_fin])
    H.op hi H.base H.hol H.lift H.cont H.discrete H.comparison
end MixedSections

section Local
variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
  {U : W.X.Opens} {Y : SchFT ℂ} {E : Set Y.X} {L G : Type} [Group G] {k : L → ℕ}
open OrderComparison BoundaryDetection

/-- The residual local condition compares genuine punctured arcs to the
analytic branch coordinates and labels their monodromy. -/
def ArcComparison (M : BoundaryModel (D := D) p a U Y E)
    (T : (c : L) → Fin (k c) → G) (Q : FiniteImage G) : Prop :=
  ∀ a : Arc M.μ E, ∃ (c : L) (P : BoundaryModel.AnalyticTransverse M (k c)) (u : ℂ → ℂ),
    AnalyticAt ℂ u 0 ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), a.trace z = (∏ j, P.φ j z) * u z) ∧
    P.Labels (c := c) T Q ∧ (AnalyticBoundary.Detected (T c) P.φ ∨
      HasShear (localGenerator (T c)) P.φ)

theorem ArcComparison.boundary {M : BoundaryModel (D := D) p a U Y E}
    {T : (c : L) → Fin (k c) → G} {Q : FiniteImage G}
    (ha : ArcComparison M T Q) (h : NC Y.π E) : AnalyticBoundary M T Q := by
  intro r hr
  obtain ⟨a,he⟩ := exists_arc (μ := M.μ) h M.snc hr.1
  obtain ⟨c,P,u,hu,hf,hl,hw⟩ := ha a
  have hp : AnalyticAt ℂ (∏ j, P.φ j) 0 := Finset.univ.analyticAt_prod fun j _ => P.analytic j
  have hsum := order_of_punctured_factor a.analytic hp hu (by simpa only [Finset.prod_apply] using hf)
  have hb := le_trans le_self_add (hsum.trans he).le
  refine ⟨c,P,hb,hl,?_⟩
  rcases hw with h1 | h2
  · exact h1
  · exact .inl (h2.word_ne_one P.analytic hb)
end Local

variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}

/-- Geometric hypotheses for the reduction. They are not part of the algorithm input. -/
def MixedStep (D : Atlas (placeOpen K s).toScheme) : Prop :=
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
    ∃ (Y : SchFT ℂ) (_ : Smooth Y.π) (_ : IsIntegral Y.X) (_ : IsProper Y.π) (E : Set Y.X),
      ∃ (h : NC Y.π E) (H : MixedSections Y (logCanonical Y.π E)) (l r d b : ℕ) (j : Fin r → ℕ) (k : Fin l → ℕ)
        (gen : ∀ i : Fin r, Fin (j i) → (Matrix (Fin d) (Fin d) ℂ)ˣ)
        (arrow : Fin b → (Matrix (Fin d) (Fin d) ℂ)ˣ)
        (T : (c : Fin l) → Fin (k c) → transportSubgroup gen arrow),
        ∃ M : BoundaryModel (D := D) (normMap W U) a U Y E,
          ArcComparison M T (boundaryImage gen arrow T h H.big)

theorem selected_of_mixed (step : MixedStep D) : SelectedStep D := by
  intro W a hred hd hx hc U hq hf hu hi hs hy hn he
  obtain ⟨Y,hsY,hiY,hpY,E,h,H,l,r,d,b,j,k,gen,arrow,T,M,ha⟩ :=
    step W a hred hd hx hc U hu hi hs hy hn he
  exact ⟨Y,hsY,hiY,E,h,H.big,l,r,d,b,j,k,gen,arrow,T,(ha.boundary h).open_word h⟩

theorem normal_of_mixed [NumberField K] (step : MixedStep D) : NormalStep D :=
  normal_of_selected (selected_of_mixed step)

#print axioms MixedSections.reference
#print axioms MixedSections.big
#print axioms ArcComparison.boundary
#print axioms selected_of_mixed
#print axioms normal_of_mixed
end
end Positive
