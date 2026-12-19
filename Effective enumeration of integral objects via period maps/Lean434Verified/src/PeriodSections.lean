import BigPeriod
import TransverseOrders
import SelectedStep

/-! # From global sections and transverse germs to a cover on the normalization

The sections, their comparison with a lift, and the common-open model must be
constructed geometrically. The analytic rank, bigness, boundary word, finite
image, ramification bound and target of general type are derived here.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter Topology OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

/-- On a single nonempty chart, equality of ratios forces the same orbit.
The lift is only required to be continuous with isolated local fibres here. -/
structure PeriodSections (X : SchFT ℂ) (L : X.X.Line) where
  d : ℕ
  pos : 0 < d
  s : X.X.Raw
  reg : (L^d).Reg s
  m : ℕ
  t : Fin m → X.X.Raw
  regs : ∀ i, (L^d).Reg (t i)
  chart : (Fin (dim X.X) → ℂ) → X.X.pt ℂ
  V : Set (Fin (dim X.X) → ℂ)
  op : IsOpen V
  ne : V.Nonempty
  unit : ∀ y ∈ V, X.π.pt (chart y) = Sp.pt (RingHom.id ℂ) ∧ (chart y).eval s ≠ 0
  analytic : ∀ x ∈ V, AnalyticAt ℂ (fun y i => (chart y).eval (t i) / (chart y).eval s) x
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
    (∀ i, (chart y).eval (t i) / (chart y).eval s = (chart x).eval (t i) / (chart x).eval s) →
    ∃ a : G, a • lift x = lift y

theorem PeriodSections.big {X : SchFT ℂ} [IsIntegral X.X] [IsProper X.π] {L : X.X.Line}
    (H : PeriodSections X L) : Big L := by
  let := H.metric
  let := H.group
  let := H.small
  let := H.action
  exact big_from_period_orbits (G := H.G) X.π L H.d H.pos H.s H.reg H.t H.regs H.chart
    (by rw [Module.finrank_pi, Fintype.card_fin]) H.op H.ne H.unit H.analytic H.lift H.cont
    H.discrete H.comparison

section Local
variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
  {U : W.X.Opens} {Y : SchFT ℂ} {E : Set Y.X} {L G : Type} [Group G] {k : L → ℕ}

/-- A nonnegative character need only detect one coordinate vanishing at the centre.
The first option also accommodates torsion monodromy. -/
def AnalyticBoundary (M : BoundaryModel (D := D) p a U Y E)
    (T : (c : L) → Fin (k c) → G) (Q : FiniteImage G) : Prop :=
  ∀ r, IsLeast (boundaryOrders M.μ.hom E) r →
    ∃ (c : L) (P : BoundaryModel.AnalyticTransverse M (k c)),
      analyticOrderAt (∏ i, P.φ i) 0 ≤ (r : ℕ∞) ∧ P.Labels (c := c) T Q ∧
      (word (T c) (fun i ↦ analyticOrderNatAt (P.φ i) 0) ≠ 1 ∨
      ∃ χ : Subgroup.closure (Set.range (T c)) →* Multiplicative ℤ,
        (∀ i, 0 ≤ (χ (localGenerator (T c) i)).toAdd) ∧
        ∃ i, P.φ i 0 = 0 ∧ 0 < (χ (localGenerator (T c) i)).toAdd)

theorem AnalyticBoundary.open_word [IsIntegral Y.X] {M : BoundaryModel (D := D) p a U Y E}
    {T : (c : L) → Fin (k c) → G} {Q : FiniteImage G}
    (ha : AnalyticBoundary M T Q) (h : NC Y.π E) : WordOpen (D := D) p a U Y E T Q := by
  apply M.wordOpen_of_analytic h
  intro r hr
  obtain ⟨c,P,hb,hl,hn⟩ := ha r hr
  refine ⟨c,P,hb,hl,?_⟩
  rcases hn with hn | ⟨χ,hs,hp⟩
  · exact hn
  · exact P.word_ne_one_of_character hb χ hs hp
end Local

variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}

/-- Geometric hypotheses for the reduction. They are not part of the algorithm input. -/
def SectionStep (D : Atlas (placeOpen K s).toScheme) : Prop :=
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
      ∃ (h : NC Y.π E) (H : PeriodSections Y (logCanonical Y.π E)) (l r d b : ℕ) (j : Fin r → ℕ) (k : Fin l → ℕ)
        (gen : ∀ i : Fin r, Fin (j i) → (Matrix (Fin d) (Fin d) ℂ)ˣ)
        (arrow : Fin b → (Matrix (Fin d) (Fin d) ℂ)ˣ)
        (T : (c : Fin l) → Fin (k c) → transportSubgroup gen arrow),
        ∃ M : BoundaryModel (D := D) (normMap W U) a U Y E,
          AnalyticBoundary M T (boundaryImage gen arrow T h H.big)

theorem selected_of_sections (step : SectionStep D) : SelectedStep D := by
  intro W a hred hd hx hc U hq hf hu hi hs hy hn he
  obtain ⟨Y,hsY,hiY,hpY,E,h,H,l,r,d,b,j,k,gen,arrow,T,M,ha⟩ :=
    step W a hred hd hx hc U hu hi hs hy hn he
  exact ⟨Y,hsY,hiY,E,h,H.big,l,r,d,b,j,k,gen,arrow,T,ha.open_word h⟩

theorem normal_of_sections [NumberField K] (step : SectionStep D) : NormalStep D :=
  normal_of_selected (selected_of_sections step)

#print axioms PeriodSections.big
#print axioms AnalyticBoundary.open_word
#print axioms selected_of_sections
#print axioms normal_of_sections
end
end Positive
