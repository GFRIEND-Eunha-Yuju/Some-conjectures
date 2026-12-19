import DengGradeMeter
import DengLogChange
import DengBoxTransport
import DengMatrixDescent

/-! # The graded differential on intersections of two marked boxes

Compare the actual markings on a germ, then push the two logarithmic
matrix contractions to a common parameter space. Only local analytic
branches are differentiated, never the principal logarithm on its cut.
-/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent Q478.Twelve.PolarizedDifferential Deng.BlockRead

namespace BoxMarking
variable {r h a} {n d : ℕ} {A : Finset (Fin n)} {A' : Finset (Fin d)}
    {ρ s ρ' s' : ℝ} {φ : Cn n → P.O.ratPt} {ψ : Cn d → P.O.ratPt}
    {δ δ' : ℝ} {p : ℤ} {l l' j j' e : ℕ}
    (m : r.BoxMarking h a φ A ρ s) (m' : r.BoxMarking h a ψ A' ρ' s')

private theorem branch_center {t : Cn n} (ht : t ∈ sncBox A ρ) :
    boxBranch A t t = logBranch A t := by
  funext i
  by_cases hi : i ∈ A
  · simp [boxBranch, logBranch, branch, hi, (ht i).2 hi]
  · simp [boxBranch, logBranch, hi]

/-- The local branch has the correct derivative on *all* coordinates, including
those where the chart was translated but no logarithm was taken. -/
theorem branch_deriv {t o : Cn n} (ht : t ∈ sncBox A ρ) (ho : ∀ i ∈ A, o i = 0)
    (hne : ∀ i, (o + t) i ≠ 0) (v : Cn n) :
    fderiv ℂ (boxBranch A t) t v =
      ∑ i, (v i / (o + t) i) • logVector A o (logBranch A t) i := by
  have hi : Function.Injective (fderiv ℂ (logProjection A) (logBranch A t)) := by
    intro u w e
    funext i
    have he := congrFun e i
    rw [logProjection_fderiv, logProjection_fderiv] at he
    split_ifs at he
    · exact neg_injective (mul_left_cancel₀ (Complex.exp_ne_zero _) he)
    · exact he
  have he : logProjection A ∘ boxBranch A t =ᶠ[𝓝 t] id := by
    filter_upwards [(sncBox_open A).mem_nhds ht] with y hy using boxBranch_proj ht hy
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (logProjection_analytic A _).differentiableAt
    (boxBranch_analytic ht).differentiableAt, branch_center ht, fderiv_id] at hd
  apply hi
  rw [← ContinuousLinearMap.comp_apply, hd, ContinuousLinearMap.id_apply, map_sum]
  simp only [map_smul, logVector_push ho, logProjection_branch ht]
  funext i
  simp [Finset.sum_apply, Pi.single_apply]
  exact (div_mul_cancel₀ _ (hne i)).symm

/-- The transition of the actual two markings at the selected lifts. -/
def changeAt (t : Cn n) (w : Cn d) :=
  r.recoordinate a (m.σ (logBranch A t)) (m'.σ (logBranch A' w))

private theorem change_formula {x : P.O.ratPt} {y z : r.V} (hy : r.v y = x) (hz : r.v z = x) :
    r.recoordinate a y z = (a.trans (LinearEquiv.baseChange ℝ ℂ N₀ N₀
      (r.frameChange ⟨y,hy⟩ ⟨z,hz⟩))).trans a.symm := by
  rw [r.frameChange_complex, recoordinate, markingToFibre, markingToFibre,
    r.coord_eq rfl hy, r.coord_eq rfl hz]
  rfl

/-- A single constant comparison works on a germ, even for different centres,
models and numbers of deleted coordinates. -/
theorem marking_germ {q : Cn e} {α : Cn e → Cn n} {β : Cn e → Cn d}
    (hα : AnalyticAt ℂ α q) (hβ : AnalyticAt ℂ β q)
    (hz : α q ∈ logBox A ρ) (hw : β q ∈ logBox A' ρ')
    (he : ∀ᶠ y in 𝓝 q, φ (logProjection A (α y)) = ψ (logProjection A' (β y))) :
    ∀ᶠ y in 𝓝 q, Carries (r.recoordinate a (m.σ (α q)) (m'.σ (β q))) (m.q (α y)) (m'.q (β y)) := by
  have hn : ∀ᶠ y in 𝓝 q, α y ∈ logBox A ρ ∧ β y ∈ logBox A' ρ' ∧
      ContinuousAt α y ∧ ContinuousAt β y ∧ φ (logProjection A (α y)) = ψ (logProjection A' (β y)) := by
    filter_upwards [hα.continuousAt.tendsto.eventually ((logBox_open A).eventually_mem hz),
      hβ.continuousAt.tendsto.eventually ((logBox_open A').eventually_mem hw),
      hα.eventually_analyticAt, hβ.eventually_analyticAt, he] with y hy hy' ha hb h
    exact ⟨hy,hy',ha.continuousAt,hb.continuousAt,h⟩
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hn
  let U := Metric.ball q ε
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp (convex_ball q ε).isPreconnected
  let τ := fun y : U ↦ m.σ (α y.val)
  let υ := fun y : U ↦ m'.σ (β y.val)
  have hτ : Continuous τ := m.cont.comp_continuous
    (continuous_iff_continuousAt.mpr fun y ↦ (hball y.property).2.2.1.comp continuous_subtype_val.continuousAt)
    (fun y ↦ (hball y.property).1)
  have hυ : Continuous υ := m'.cont.comp_continuous
    (continuous_iff_continuousAt.mpr fun y ↦ (hball y.property).2.2.2.1.comp continuous_subtype_val.continuousAt)
    (fun y ↦ (hball y.property).2.1)
  have ht (y : U) : r.v (τ y) = φ (logProjection A (α y.val)) := m.proj _ (hball y.property).1
  have hv (y : U) : r.v (υ y) = φ (logProjection A (α y.val)) :=
    (m'.proj _ (hball y.property).2.1).trans (hball y.property).2.2.2.2.symm
  have hc := r.frameChange_locallyConstant hτ hυ ht hv
  let q₀ : U := ⟨q, Metric.mem_ball_self hε⟩
  filter_upwards [Metric.ball_mem_nhds q hε] with y hy
  let y₀ : U := ⟨y,hy⟩
  have hxy : r.recoordinate a (τ q₀) (υ q₀) = r.recoordinate a (τ y₀) (υ y₀) := by
    rw [change_formula (a := a) (ht q₀) (hv q₀), change_formula (a := a) (ht y₀) (hv y₀),
      hc.apply_eq_of_preconnectedSpace q₀ y₀]
  change Carries (r.recoordinate a (τ q₀) (υ q₀)) _ _
  rw [hxy]
  exact (m.marking_transport m' (hball hy).1 (hball hy).2.1 (hball hy).2.2.2.2).1

/-- Period flag in ordinary box coordinates, with a branch centred at `t`. -/
def periodAt (t : Cn n) := m.q ∘ boxBranch A t

theorem periodAt_center {t : Cn n} (ht : t ∈ sncBox A ρ) :
    m.periodAt t t = m.q (logBranch A t) := by
  rw [periodAt, Function.comp_apply, branch_center ht]

theorem periodAt_horizontal {t : Cn n} (ht : t ∈ sncBox A ρ) : HAt (m.periodAt t) t := by
  have hq : HAt m.q (boxBranch A t t) := by
    rw [branch_center ht]; exact m.horiz _ (logBranch_mem ht)
  exact Horizontal.comp (f := fun z ↦ (m.q z).fil) (φ := boxBranch A t) hq (boxBranch_analytic ht)

theorem change_carries {t : Cn n} {w : Cn d} (ht : t ∈ sncBox A ρ) (hw : w ∈ sncBox A' ρ')
    (he : φ t = ψ w) :
    Carries (m.changeAt m' t w) (m.q (logBranch A t)) (m'.q (logBranch A' w)) ∧
      ∀ u v, (r.markedModel h a m'.u).h (m.changeAt m' t w u) (m.changeAt m' t w v) =
        (r.markedModel h a m.u).h u v :=
  m.marking_transport m' (logBranch_mem ht) (logBranch_mem hw)
    (by rw [logProjection_branch ht, logProjection_branch hw, he])

/-- The only overlap datum is equality of the two maps to the base as germs.
Neither a constant transition nor a derivative identity is assumed. -/
theorem lowering_change {q : Cn e} {g : Cn e → Cn n} {g' : Cn e → Cn d}
    (hg : AnalyticAt ℂ g q) (hg' : AnalyticAt ℂ g' q)
    (ht : g q ∈ sncBox A ρ) (hw : g' q ∈ sncBox A' ρ')
    (he : φ ∘ g =ᶠ[𝓝 q] ψ ∘ g') (v : Cn e) :
    lowering (m'.periodAt (g' q) ∘ g') q v =
      (m.changeAt m' (g q) (g' q)).conj (lowering (m.periodAt (g q) ∘ g) q v) := by
  have hα := (boxBranch_analytic ht).comp hg
  have hβ := (boxBranch_analytic hw).comp hg'
  have hz : (boxBranch A (g q) ∘ g) q ∈ logBox A ρ := by
    rw [Function.comp_apply, branch_center ht]; exact logBranch_mem ht
  have hw' : (boxBranch A' (g' q) ∘ g') q ∈ logBox A' ρ' := by
    rw [Function.comp_apply, branch_center hw]; exact logBranch_mem hw
  have hc := m.marking_germ m' hα hβ hz hw' (by
    filter_upwards [hg.continuousAt.tendsto.eventually ((sncBox_open A).eventually_mem ht),
      hg'.continuousAt.tendsto.eventually ((sncBox_open A').eventually_mem hw),he] with y hy hy' ey
    rw [Function.comp_apply, Function.comp_apply, boxBranch_proj ht hy, boxBranch_proj hw hy']
    exact ey)
  simp only [Function.comp_apply, branch_center ht, branch_center hw] at hc
  exact lowering_marked (F := m.periodAt (g q) ∘ g) (H := m'.periodAt (g' q) ∘ g')
    (Horizontal.comp (f := fun y ↦ (m.periodAt (g q) y).fil) (φ := g) (m.periodAt_horizontal ht) hg)
    (Horizontal.comp (f := fun y ↦ (m'.periodAt (g' q) y).fil) (φ := g') (m'.periodAt_horizontal hw) hg')
    (m.change_carries m' ht hw he.eq_of_nhds).2 hc v

namespace QuotColumns
variable {m m'} (X : m.QuotColumns δ p l) (Y : m.QuotColumns δ (p-1) l')
    (X' : m'.QuotColumns δ' p j) (Y' : m'.QuotColumns δ' (p-1) j')
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hδ' : 0 < δ') (hδρ' : δ' ≤ ρ')

/-- Values of the graded columns at the distinguished lift. -/
def readAt (hδ : 0 < δ) (hδρ : δ ≤ ρ) (t : Cn n) : Cn l →ₗ[ℂ] Cn k :=
  (X.projected hδ hδρ).read (logBranch A t)

/-- Evaluate the descended matrix-valued log form on an ordinary vector. -/
def contract (hδ : 0 < δ) (hδρ : δ ≤ ρ) (o t v : Cn n) : Cn l →ₗ[ℂ] Cn l' :=
  ∑ i, (v i / (o + t) i) • X.matrix Y hδ hδρ o i t

theorem read_contract {t o : Cn n} (ht : t ∈ sncBox A δ) (ho : ∀ i ∈ A, o i = 0)
    (hne : ∀ i, (o + t) i ≠ 0) (v : Cn n) (u : Cn l) :
    Y.readAt hδ hδρ t (X.contract Y hδ hδρ o t v u) =
      lowering (m.periodAt t) t v (X.readAt hδ hδρ t u) := by
  have hh : HAt m.q (boxBranch A t t) := by
    rw [branch_center ht]; exact m.horiz _ (smaller_logBox hδ hδρ (logBranch_mem ht))
  rw [periodAt, lowering_pullback hh (boxBranch_analytic ht), branch_center ht,
    branch_deriv ht ho hne]
  simp only [readAt, contract, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := X.matrix_apply Y hδ hδρ o i (logBranch_mem ht) u
  rw [logProjection_branch ht] at hi
  rw [hi]

/-- Construct the change of graded basis. In particular no matching of ranks or
input transition matrix is needed. -/
theorem exists_gradeChange {t : Cn n} {w : Cn d}
    (ht : t ∈ sncBox A δ) (hw : w ∈ sncBox A' δ') (he : φ t = ψ w) :
    ∃ B : Cn l ≃ₗ[ℂ] Cn j, ∀ u, X'.readAt hδ' hδρ' w (B u) =
      m.changeAt m' t w (X.readAt hδ hδρ t u) := by
  let E := m.changeAt m' t w
  have ht₁ : t ∈ sncBox A ρ := fun i ↦ ⟨lt_of_lt_of_le (ht i).1 hδρ, (ht i).2⟩
  have hw₁ : w ∈ sncBox A' ρ' := fun i ↦ ⟨lt_of_lt_of_le (hw i).1 hδρ', (hw i).2⟩
  have hc := m.change_carries m' ht₁ hw₁ he
  have hp (v) : (m'.q (logBranch A' w)).Q p (E v) = E ((m.q (logBranch A t)).Q p v) :=
    hc.1.graded_projection hc.2 p v
  let L := E.toLinearMap.comp (X.readAt hδ hδρ t)
  let N := X'.readAt hδ' hδρ' w
  have hi : Function.Injective L := E.injective.comp ((X.projected hδ hδρ).read_injective (logBranch_mem ht))
  have hi' : Function.Injective N := (X'.projected hδ' hδρ').read_injective (logBranch_mem hw)
  have hr : LinearMap.range L = LinearMap.range N := by
    change _ = LinearMap.range ((X'.projected hδ' hδρ').read (logBranch A' w))
    rw [(X'.projected hδ' hδρ').read_range (logBranch_mem hw)]
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      have eq : (m'.q (logBranch A' w)).Q p (L u) = L u := by
        change (m'.q _).Q p (E ((X.projected hδ hδρ).read _ u)) = _
        rw [hp, Q_on_grade _ _ ((X.projected hδ hδρ).read_mem _ u), ite_eq_left rfl]
        rfl
      exact eq ▸ (m'.q (logBranch A' w)).Q_mem p (L u)
    · intro v hv
      have heq : E ((m.q (logBranch A t)).Q p (E.symm v)) = v := by
        rw [← hp, E.apply_symm_apply, Q_on_grade _ _ hv, ite_eq_left rfl]
      have hr : (m.q (logBranch A t)).Q p (E.symm v) ∈
          LinearMap.range ((X.projected hδ hδρ).read (logBranch A t)) := by
        rw [(X.projected hδ hδρ).read_range (logBranch_mem ht)]; exact (m.q _).Q_mem p _
      obtain ⟨u,hu⟩ := hr
      exact ⟨u,(congrArg E hu).trans heq⟩
  let Z := (LinearEquiv.ofInjective L hi).trans (LinearEquiv.ofEq _ _ hr)
  let W := LinearEquiv.ofInjective N hi'
  exact ⟨Z.trans W.symm,fun u ↦ congrArg Subtype.val (W.apply_symm_apply (Z u))⟩

theorem read_contract_pullback {q : Cn e} {g : Cn e → Cn n} {o : Cn n}
    (hg : AnalyticAt ℂ g q) (ht : g q ∈ sncBox A δ) (ho : ∀ i ∈ A, o i = 0)
    (hne : ∀ i, (o + g q) i ≠ 0) (v : Cn e) (u : Cn l) :
    Y.readAt hδ hδρ (g q) (X.contract Y hδ hδρ o (g q) (fderiv ℂ g q v) u) =
      lowering (m.periodAt (g q) ∘ g) q v (X.readAt hδ hδρ (g q) u) := by
  have ht₁ : g q ∈ sncBox A ρ := fun i ↦ ⟨lt_of_lt_of_le (ht i).1 hδρ, (ht i).2⟩
  rw [X.read_contract Y hδ hδρ ht ho hne, lowering_pullback (m.periodAt_horizontal ht₁) hg]

/-- Change of both graded bases and of the parameter. Taking `g = id` gives
the usual matrix change law with the Jacobian of the transition `g'`.
The two graded isomorphisms are constructed before choosing the direction. -/
theorem matrix_change {q : Cn e} {g : Cn e → Cn n} {g' : Cn e → Cn d} {o : Cn n} {o' : Cn d}
    (hg : AnalyticAt ℂ g q) (hg' : AnalyticAt ℂ g' q)
    (ht : g q ∈ sncBox A δ) (hw : g' q ∈ sncBox A' δ')
    (he : φ ∘ g =ᶠ[𝓝 q] ψ ∘ g') (ho : ∀ i ∈ A, o i = 0) (ho' : ∀ i ∈ A', o' i = 0)
    (hne : ∀ i, (o + g q) i ≠ 0) (hne' : ∀ i, (o' + g' q) i ≠ 0) :
    ∃ (B : Cn l ≃ₗ[ℂ] Cn j) (C : Cn l' ≃ₗ[ℂ] Cn j'),
      (∀ u, X'.readAt hδ' hδρ' (g' q) (B u) = m.changeAt m' (g q) (g' q) (X.readAt hδ hδρ (g q) u)) ∧
      (∀ u, Y'.readAt hδ' hδρ' (g' q) (C u) = m.changeAt m' (g q) (g' q) (Y.readAt hδ hδρ (g q) u)) ∧
      ∀ v u, C (X.contract Y hδ hδρ o (g q) (fderiv ℂ g q v) u) =
        X'.contract Y' hδ' hδρ' o' (g' q) (fderiv ℂ g' q v) (B u) := by
  obtain ⟨B,hB⟩ := X.exists_gradeChange X' hδ hδρ hδ' hδρ' ht hw he.eq_of_nhds
  obtain ⟨C,hC⟩ := Y.exists_gradeChange Y' hδ hδρ hδ' hδρ' ht hw he.eq_of_nhds
  have ht₁ : g q ∈ sncBox A ρ := fun i ↦ ⟨lt_of_lt_of_le (ht i).1 hδρ, (ht i).2⟩
  have hw₁ : g' q ∈ sncBox A' ρ' := fun i ↦ ⟨lt_of_lt_of_le (hw i).1 hδρ', (hw i).2⟩
  refine ⟨B,C,hB,hC,fun v u ↦ ?_⟩
  have hi : Function.Injective (Y'.readAt hδ' hδρ' (g' q)) :=
    (Y'.projected hδ' hδρ').read_injective (logBranch_mem hw)
  apply hi
  rw [hC, X.read_contract_pullback Y hδ hδρ hg ht ho hne,
    X'.read_contract_pullback Y' hδ' hδρ' hg' hw ho' hne', hB,
    m.lowering_change m' hg hg' ht₁ hw₁ he, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
end QuotColumns

section Tests
open AlgebraicBlocks OAI.NumberTheory.Transcendence.PeriodRelations.Picard
variable {Z : SchFT ℂ} {D : Set Z.X} {P₁ B₁ : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    {x : Z.ratPt} {hx : x.val.support ∉ D} {C C₀ : WeightChart D P₁ B₁ V₁ V₂}
    {hU : x ∈ C.U} {h₀ : x ∈ C₀.U}

/-- Identify the unextended coefficients at an interior point with those of
one marked box. No lifts of sections or differential comparisons are fields. -/
structure MatrixAt (r : F.Restriction) (h : PureFrameGrading.Compatible b G F.A F.q)
    (a : Cn k ≃ₗ[ℂ] E₀) (p : ℤ) (C : WeightChart D P₁ B₁ V₁ V₂)
    (hx : x.val.support ∉ D) (hU : x ∈ C.U) where
  active : Finset (Fin C.n)
  radius : ℝ
  strip : ℝ
  δ : ℝ
  pos : 0 < δ
  le : δ ≤ radius
  map : Cn C.n → P.O.ratPt
  mark : r.BoxMarking h a map active radius strip
  X : mark.QuotColumns δ p C.r
  Y : mark.QuotColumns δ (p-1) C.t
  offset : Cn C.n
  van : ∀ i ∈ active, offset i = 0
  mem : logFrameCoords C.w x - offset ∈ sncBox active δ
  coeff : ∀ i, C.A i ⟨⟨x,hx⟩,hU⟩ = X.matrix Y pos le offset i (logFrameCoords C.w x - offset)

namespace MatrixAt
variable (N : MatrixAt r h a p C hx hU) (Ref : MatrixAt r h a p C₀ hx h₀)
    (hD : SNC Z.π D) {w : Fin e → Z.X.Raw} {ι : Cn e → Z.ratPt}

def coord (y : Z.ratPt) := logFrameCoords C.w y - N.offset

def base := N.map ∘ N.coord

def source (j : Fin C.r) := N.X.readAt N.pos N.le (N.coord x) (Pi.single j 1)

def target (i : Fin C.t) := N.Y.readAt N.pos N.le (N.coord x) (Pi.single i 1)

theorem target_independent : LinearIndependent ℂ N.target := by
  unfold target
  simp only [QuotColumns.readAt, ProjectedFrame.read_single]
  exact (N.Y.projected N.pos N.le).ind _ (logBranch_mem N.mem)

theorem mem_radius : N.coord x ∈ sncBox N.active N.radius :=
  fun i ↦ ⟨lt_of_lt_of_le (N.mem i).1 N.le, (N.mem i).2⟩

theorem analytic_coord {q : Cn e} (hι : HolAt ι q) (he : ι q = x) :
    AnalyticAt ℂ (N.coord ∘ ι) q := by
  have hu : HolAt (logFrameCoords C.w) (ι q) := by
    rw [he]; exact (holIsoAt_logFrame _ (C.locus hU)).holAt
  have ha : AnalyticAt ℂ (logFrameCoords C.w ∘ ι) q := holAt_iff.mp (hu.comp hι)
  exact ha.sub analyticAt_const

/-- Compute the test in the marked fibre, in every direction of an arbitrary
source chart. The only frame comparison here is at the point, in the target. -/
theorem test_marked (hw : x ∈ logFrameLocus D w) (hι : HolAt ι (logFrameCoords w x))
    (hl : ι ∘ logFrameCoords w =ᶠ[𝓝 x] id) (b₁ : B₁ x →ₛₗ[fibreEval x] Cn k)
    (E : Cn k ≃ₗ[ℂ] Cn k) (hb : ∀ i, E (b₁ (C.v i x)) = N.target i) (v : Cn e) (j : Fin C.r) :
    E (C.test hD ⟨⟨x,hx⟩,hU⟩ b₁ (directional hD hw.2 v) j) =
      lowering (N.mark.periodAt (N.coord x) ∘ (N.coord ∘ ι)) (logFrameCoords w x) v (N.source j) := by
  have he : ι (logFrameCoords w x) = x := hl.eq_of_nhds
  have ht : (N.coord ∘ ι) (logFrameCoords w x) ∈ sncBox N.active N.δ := by
    rw [Function.comp_apply, he]; exact N.mem
  have ho : N.offset + N.coord x = logFrameCoords C.w x := add_sub_cancel _ _
  have hn : ∀ i, (N.offset + (N.coord ∘ ι) (logFrameCoords w x)) i ≠ 0 := by
    rw [Function.comp_apply, he, ho]; exact fun i ↦ interior_ne hD (C.locus hU).2 hx i
  have hc := N.X.read_contract_pullback N.Y N.pos N.le (N.analytic_coord hι he) ht N.van hn v
    (Pi.single j 1)
  have hd : fderiv ℂ (N.coord ∘ ι) (logFrameCoords w x) =
      fderiv ℂ (logFrameCoords C.w ∘ ι) (logFrameCoords w x) :=
    fderiv_sub_const (f := logFrameCoords C.w ∘ ι) N.offset
  rw [Function.comp_apply, he, hd] at hc
  rw [source, ← hc, C.test_fderiv hD hw.2 hx hU hw.1 (fun _ ↦ rfl) hι hl b₁ v j,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [map_sum, map_smul, hb, N.coeff, QuotColumns.contract, LinearMap.sum_apply,
    LinearMap.smul_apply, ho]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [target, QuotColumns.readAt, ProjectedFrame.read_single]
  simp only [ProjectedFrame.read, Fintype.linearCombination_apply, Finset.smul_sum, coord]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

/-- From the reference marking to the marking of `N`. -/
def fromRef := Ref.mark.changeAt N.mark (Ref.coord x) (N.coord x)

/-- Read a test back in a single reference period map. Both comparisons
of frames concern only their values, not the derivatives of any sections. -/
theorem test_reference (hw : x ∈ logFrameLocus D w) (hι : HolAt ι (logFrameCoords w x))
    (hl : ι ∘ logFrameCoords w =ᶠ[𝓝 x] id) (he : Ref.base =ᶠ[𝓝 x] N.base)
    (a₁ : P₁ x →ₛₗ[fibreEval x] Cn k) (b₁ : B₁ x →ₛₗ[fibreEval x] Cn k)
    (ha : ∀ j, N.fromRef Ref (a₁ (C.u j x)) = N.source j)
    (hb : ∀ i, N.fromRef Ref (b₁ (C.v i x)) = N.target i) (v : Cn e) (j : Fin C.r) :
    C.test hD ⟨⟨x,hx⟩,hU⟩ b₁ (directional hD hw.2 v) j =
      lowering (Ref.mark.periodAt (Ref.coord x) ∘ (Ref.coord ∘ ι)) (logFrameCoords w x) v
        (a₁ (C.u j x)) := by
  have hi : ι (logFrameCoords w x) = x := hl.eq_of_nhds
  have ht : (Ref.coord ∘ ι) (logFrameCoords w x) ∈ sncBox Ref.active Ref.radius := by
    rw [Function.comp_apply, hi]; exact Ref.mem_radius
  have hu : (N.coord ∘ ι) (logFrameCoords w x) ∈ sncBox N.active N.radius := by
    rw [Function.comp_apply, hi]; exact N.mem_radius
  have hi' : Tendsto ι (𝓝 (logFrameCoords w x)) (𝓝 x) := by
    have hι' := hι.continuousAt.tendsto
    rw [hi] at hι'; exact hι'
  have hc := Ref.mark.lowering_change N.mark (Ref.analytic_coord hι hi) (N.analytic_coord hι hi)
    ht hu (he.comp_tendsto hi') v
  simp only [Function.comp_apply, hi] at hc
  apply (N.fromRef Ref).injective
  rw [N.test_marked hD hw hι hl b₁ _ hb, ← ha j, hc, fromRef, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- The common source readout is automatically of the required grade. -/
theorem source_grade (he : Ref.base x = N.base x) {u : Cn k} {j : Fin C.r}
    (ha : N.fromRef Ref u = N.source j) :
    u ∈ (Ref.mark.q (logBranch Ref.active (Ref.coord x))).grade p := by
  have hc := Ref.mark.change_carries N.mark Ref.mem_radius N.mem_radius he
  have hq : (Ref.mark.q (logBranch Ref.active (Ref.coord x))).Q p u = u := by
    apply (N.fromRef Ref).injective
    have hE : (N.mark.q (logBranch N.active (N.coord x))).Q p (N.fromRef Ref u) =
        N.fromRef Ref ((Ref.mark.q (logBranch Ref.active (Ref.coord x))).Q p u) :=
      hc.1.graded_projection hc.2 p u
    rw [← hE, ha]
    exact (Q_on_grade _ _ ((N.X.projected N.pos N.le).read_mem _ _)).trans (ite_eq_left rfl)
  exact hq ▸ (Ref.mark.q _).Q_mem p u

/-- Both stalk readouts are determined by the actual bases of the reference
chart. The overlap criterion below does not quantify over readout maps. -/
def sourceEval : P₁ x →ₛₗ[fibreEval x] Cn k :=
  basisEval (fibreEval x) (C.bu x hU).choose N.source

def targetEval : B₁ x →ₛₗ[fibreEval x] Cn k :=
  basisEval (fibreEval x) (C.bv x hU).choose N.target

theorem sourceEval_u (j : Fin C.r) : N.sourceEval (C.u j x) = N.source j := by
  rw [← (C.bu x hU).choose_spec j, sourceEval, basisEval_basis]

theorem targetEval_v (i : Fin C.t) : N.targetEval (C.v i x) = N.target i := by
  rw [← (C.bv x hU).choose_spec i, targetEval, basisEval_basis]

theorem fromRef_self (v : Cn k) : N.fromRef N v = v := by
  simp only [fromRef, changeAt, recoordinate, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

variable {I : Type} (T : I → WeightChart D P₁ B₁ V₁ V₂)

/-- An interior overlap test using only the actual coefficient matrices,
equality of the two base maps as germs, and two **value** comparisons in the
stalk bases. The common period map, horizontal lifts, and all derivative
identities required by `WeightChart.Tests` are constructed in the proof. -/
theorem tests
    (boxes : ∀ i, ∀ hi : x ∈ (T i).U, MatrixAt r h a p (T i) hx hi)
    (he : ∀ i hi, Ref.base =ᶠ[𝓝 x] (boxes i hi).base)
    (ha : ∀ i hi j, (boxes i hi).fromRef Ref (Ref.sourceEval ((T i).u j x)) = (boxes i hi).source j)
    (hb : ∀ i hi j, (boxes i hi).fromRef Ref (Ref.targetEval ((T i).v j x)) = (boxes i hi).target j) :
    WeightChart.Tests hD T (r.markedModel h a Ref.mark.u) x hx := by
  let q := logFrameCoords C₀.w x
  have hw := C₀.locus h₀
  obtain ⟨χ,hχ,hl,_⟩ := (holIsoAt_logFrame C₀.w hw).exists_inverse
  have hq : χ q = x := hl.eq_of_nhds
  let g := Ref.coord ∘ χ
  let Φ := Ref.mark.periodAt (Ref.coord x) ∘ g
  have hg : AnalyticAt ℂ g q := Ref.analytic_coord hχ hq
  have ht : g q = Ref.coord x := congrArg Ref.coord hq
  have hh : HAt Φ q := by
    have hp : HAt (Ref.mark.periodAt (Ref.coord x)) (g q) := by
      rw [ht]; exact Ref.mark.periodAt_horizontal Ref.mem_radius
    exact Horizontal.comp (f := fun y ↦ (Ref.mark.periodAt (Ref.coord x) y).fil) (φ := g) hp hg
  have hΦ : Φ q = Ref.mark.q (logBranch Ref.active (Ref.coord x)) := by
    rw [show Φ q = Ref.mark.periodAt (Ref.coord x) (g q) from rfl, ht,
      Ref.mark.periodAt_center Ref.mem_radius]
  refine ⟨C₀.n,C₀.t,_,hw.2,Φ,q,p,Ref.sourceEval,(C₀.bv x h₀).choose,Ref.target,hh,
    Ref.target_independent,fun i hi ↦ ?_⟩
  have lift (j : Fin (T i).r) : ∃ s, IsSection (fun y ↦ (Φ y).fil) q p s ∧
      Ref.sourceEval ((T i).u j x) = (Φ q).Q p (s q) := by
    have hm : Ref.sourceEval ((T i).u j x) ∈ (Φ q).grade p := by
      rw [hΦ]; exact (boxes i hi).source_grade Ref (he i hi).eq_of_nhds (ha i hi j)
    obtain ⟨s,hs,hs',_⟩ := hh.lift p _ hm.1
    exact ⟨s,hs,by rw [hs', Q_on_grade _ _ hm, ite_eq_left rfl]⟩
  choose s hs hs' using lift
  refine ⟨s,hs,hs',fun j d ↦ ?_⟩
  have htest := (boxes i hi).test_reference Ref hD hw hχ hl (he i hi)
    Ref.sourceEval Ref.targetEval (ha i hi) (hb i hi) (Pi.single d 1) j
  rw [hs' j, lowering_section (F := Φ) hh (hs j)] at htest
  exact htest

/-- Use a possibly different marked model at every point. This is the actual
compatibility predicate consumed by `LocalMatrix.arrow`, without a choice of
a global marked model or of any common derivatives on overlapping charts. -/
theorem compatible
    (boxes : ∀ (y : Z.ratPt) (hy : y.val.support ∉ D) i, ∀ hi : y ∈ (T i).U,
      MatrixAt r h a p (T i) hy hi)
    (overlap : ∀ y hy i j hi hj,
      let A := boxes y hy i hi
      let B := boxes y hy j hj
      A.base =ᶠ[𝓝 y] B.base ∧
      (∀ u, B.fromRef A (A.sourceEval ((T j).u u y)) = B.source u) ∧
      (∀ v, B.fromRef A (A.targetEval ((T j).v v y)) = B.target v)) :
    LocalMatrix.Compatible (fun i ↦ (T i).matrix hD) D := by
  intro i j y hi hj hy u d
  have ht := (boxes y hy i hi).tests hD T (boxes y hy)
    (fun t h ↦ (overlap y hy i t hi h).1) (fun t h ↦ (overlap y hy i t hi h).2.1)
    (fun t h ↦ (overlap y hy i t hi h).2.2)
  obtain ⟨n,t,z,c,Φ,q,p',a',e',f',hh,hf,hs⟩ := WeightChart.reads hD T hy ht
  obtain ⟨s,hs₁,ha₁,ht₁⟩ := hs i hi
  obtain ⟨s',hs₂,ha₂,ht₂⟩ := hs j hj
  rw [← ((T i).matrix hD).map_v hi u]
  apply detect_log_tensor hD c e' f' _ _ hy hf _ d
  intro v
  exact (lowering_of_columns hD c ((T i).matrix hD) a' e' f' hy hi hh s hs₁ ha₁ ht₁ _ _).symm.trans
    (lowering_of_columns hD c ((T j).matrix hD) a' e' f' hy hj hh s' hs₂ ha₂ ht₂ _ _)

end MatrixAt

namespace QuotColumns
variable {m m'} (X : m.QuotColumns δ p l) (X' : m'.QuotColumns δ' p j)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hδ' : 0 < δ') (hδρ' : δ' ≤ ρ')

/-- A zero-order frame comparison is exactly a congruence of the original
unprojected columns modulo the upper filtration. The reference coefficients
are obtained by evaluating the actual expansion in the stalk basis. -/
theorem basis_change_iff {t : Cn n} {w : Cn d}
    (ht : t ∈ sncBox A δ) (hw : w ∈ sncBox A' δ') (he : φ t = ψ w)
    {W : Type} [AddCommGroup W] [Module ((HolSheaf Z.ratPt) x) W]
    (B : Basis (Fin l) ((HolSheaf Z.ratPt) x) W) (y : W) (i : Fin j) :
    m.changeAt m' t w (basisEval (fibreEval x) B
      (fun u ↦ X.readAt hδ hδρ t (Pi.single u 1)) y) = X'.readAt hδ' hδρ' w (Pi.single i 1) ↔
    (∑ u, fibreEval x (B.repr y u) • X.v u t) -
      (m.generalFrame t).symm (m'.generalFrame w (X'.v i w)) ∈ m.gauged (p+1) t := by
  have ht₁ : t ∈ sncBox A ρ := fun i ↦ ⟨lt_of_lt_of_le (ht i).1 hδρ, (ht i).2⟩
  have hw₁ : w ∈ sncBox A' ρ' := fun i ↦ ⟨lt_of_lt_of_le (hw i).1 hδρ', (hw i).2⟩
  let u := ∑ j, fibreEval x (B.repr y j) • X.v j t
  let v := (m.generalFrame t).symm (m'.generalFrame w (X'.v i w))
  let E := m.changeAt m' t w
  let g := m.gaugeAt (logBranch A t)
  have hum : u ∈ m.gauged p t := Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (X.mem t ht j)
  have hvm : v ∈ m.gauged p t := (m.gauged_compare m' ht₁ hw₁ he
    ((m.generalFrame t).apply_symm_apply _) p).mpr (X'.mem w hw i)
  have hu : basisEval (fibreEval x) B (fun j ↦ X.readAt hδ hδρ t (Pi.single j 1)) y =
      (m.q (logBranch A t)).Q p (g u) := by
    change (∑ j, fibreEval x (B.repr y j) • X.readAt hδ hδρ t (Pi.single j 1)) = _
    simp only [readAt, ProjectedFrame.read_single, projected, lift, logProjection_branch ht, u, g,
      map_sum, map_smul]
  have hv : E (g v) = m'.gaugeAt (logBranch A' w) (X'.v i w) := by
    simp only [E, g, v, changeAt, recoordinate, generalFrame, gaugeAt, LinearEquiv.trans_apply,
      LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  have hc := m.change_carries m' ht₁ hw₁ he
  have hv' : X'.readAt hδ' hδρ' w (Pi.single i 1) = E ((m.q (logBranch A t)).Q p (g v)) := by
    have hp : (m'.q (logBranch A' w)).Q p (E (g v)) = E ((m.q (logBranch A t)).Q p (g v)) :=
      hc.1.graded_projection hc.2 p (g v)
    rw [← hp, hv, readAt, ProjectedFrame.read_single]
    change (m'.q _).Q p (m'.gaugeAt _ (X'.v i (logProjection A' (logBranch A' w)))) = _
    rw [logProjection_branch hw]
  rw [hu,hv',E.injective.eq_iff]
  change _ ↔ u - v ∈ m.gauged (p+1) t
  rw [projected_eq_iff _ ((m.mem_gauged p u).mp hum) ((m.mem_gauged p v).mp hvm),
    m.mem_gauged, map_sub]
end QuotColumns

/-- For the geometric application it suffices to compare the two *ordinary*
quotient frames. There are no flag projections or derivatives in the overlap
hypothesis. The same assertion covers charts with zero graded rank. -/
theorem MatrixAt.compatible_of_quotients (hD : SNC Z.π D) {I : Type}
    (T : I → WeightChart D P₁ B₁ V₁ V₂)
    (boxes : ∀ (y : Z.ratPt) (hy : y.val.support ∉ D) i, ∀ hi : y ∈ (T i).U,
      MatrixAt r h a p (T i) hy hi)
    (overlap : ∀ y hy i j hi hj,
      let A := boxes y hy i hi
      let B := boxes y hy j hj
      let τ := (B.mark.generalFrame (B.coord y)).trans (A.mark.generalFrame (A.coord y)).symm
      A.base =ᶠ[𝓝 y] B.base ∧
      (∀ u, (∑ v, fibreEval y (((T i).bu y hi).choose.repr ((T j).u u y) v) • A.X.v v (A.coord y)) -
        τ (B.X.v u (B.coord y)) ∈ A.mark.gauged (p+1) (A.coord y)) ∧
      (∀ u, (∑ v, fibreEval y (((T i).bv y hi).choose.repr ((T j).v u y) v) • A.Y.v v (A.coord y)) -
        τ (B.Y.v u (B.coord y)) ∈ A.mark.gauged p (A.coord y))) :
    LocalMatrix.Compatible (fun i ↦ (T i).matrix hD) D := by
  refine MatrixAt.compatible hD T boxes ?_
  intro y hy i j hi hj
  let A := boxes y hy i hi
  let B := boxes y hy j hj
  obtain ⟨he,ha,hb⟩ := overlap y hy i j hi hj
  refine ⟨he,fun u ↦ ?_,fun u ↦ ?_⟩
  · exact (A.X.basis_change_iff B.X A.pos A.le B.pos B.le A.mem B.mem he.eq_of_nhds
      ((T i).bu y hi).choose ((T j).u u y) u).mpr (ha u)
  · apply (A.Y.basis_change_iff B.Y A.pos A.le B.pos B.le A.mem B.mem he.eq_of_nhds
      ((T i).bv y hi).choose ((T j).v u y) u).mpr
    rw [sub_add_cancel]; exact hb u
end Tests

#print axioms branch_deriv
#print axioms marking_germ
#print axioms lowering_change
#print axioms QuotColumns.exists_gradeChange
#print axioms QuotColumns.read_contract_pullback
#print axioms QuotColumns.matrix_change
#print axioms MatrixAt.test_marked
#print axioms MatrixAt.test_reference
#print axioms MatrixAt.tests
#print axioms MatrixAt.compatible
#print axioms QuotColumns.basis_change_iff
#print axioms MatrixAt.compatible_of_quotients
end BoxMarking
end SelectedFrame.Restriction
end Positive.Active
end
