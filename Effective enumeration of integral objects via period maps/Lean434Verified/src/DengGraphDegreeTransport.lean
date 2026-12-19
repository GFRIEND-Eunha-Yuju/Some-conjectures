import DengGraphDegreeFree
import DengTensorStepDerivative
import DengFilteredCoframe
import DengWeightRestrict
import DengWeightHiggs

/-! # Restriction and local Higgs tests for the graded tensor readings

Shrinking an ambient neighbourhood preserves the filtered lift test and the
nearby slow-growth conditions, even at centres on the boundary. On the open
stratum the true Higgs action can be tested in a single period chart, using
only scalar entries between fixed central graded spaces. Differentiating a
filtered representative supplies these holomorphic entries for holomorphic
directions, in particular for the actual logarithmic coordinate axes.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 6500
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 850000
open Filter Topology AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng.FilteredReadings
open private holAt_incl_iff from DengWeightRestrict
variable {Y : SchFT ℂ} {D : Set Y.X} {U W : Set Y.ratPt} {y : Y.ratPt}
    {ι E H : Type} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (C : FilteredReadings D U ι E H) (i : W ⊆ U)

/-- Keep the markings, all projections, and the metric, changing only the domain. -/
def restrictDomain : FilteredReadings D W ι E H where
  domain a p := C.domain a (OffOn.incl i p)
  read a p := C.read a (OffOn.incl i p)
  step a p := C.step a (OffOn.incl i p)
  proj a p := C.proj a (OffOn.incl i p)
  metric p := C.metric (OffOn.incl i p)

omit [Module ℂ E] in
private theorem extend_off (v : OffOn D W → E) : ∃ w : OffOn D U → E, w ∘ OffOn.incl i = v := by
  have hinj : Function.Injective (OffOn.incl (D := D) i) :=
    fun _ _ he ↦ Subtype.ext (congrArg (fun q : OffOn D U ↦ q.val) he)
  exact hinj.surjective_comp_right' (0 : OffOn D U → E) v

/-- Only a neighbourhood of the lift centre is needed. The extension of a
representative in the reverse direction is arbitrary outside that germ. -/
theorem liftAt_restrict_iff {p : OffOn D W} (hp : W ∈ 𝓝 p.val.val) (s : OffOn D U → E) :
    C.LiftAt s (OffOn.incl i p) ↔ (C.restrictDomain i).LiftAt (s ∘ OffOn.incl i) p := by
  have hm : Filter.map (OffOn.incl i) (𝓝 p) = 𝓝 (OffOn.incl i p) := by
    rw [← punctOn_eq_nhds_off, ← punctOn_eq_nhds_off (OffOn.incl i p)]
    exact map_punctOn_incl D hp i
  constructor
  · intro hs a ha
    obtain ⟨v, hv, he⟩ := hs a ha
    rw [← hm, eventually_map] at he
    exact ⟨v ∘ OffOn.incl i, fun l ↦ (holAt_incl_iff i hp (fun q ↦ l (v q))).mp (hv l), he⟩
  · intro hs a ha
    obtain ⟨v, hv, he⟩ := hs a ha
    obtain ⟨w, rfl⟩ := extend_off i v
    refine ⟨w, fun l ↦ (holAt_incl_iff i hp (fun q ↦ l (w q))).mpr (hv l), ?_⟩
    rw [← hm, eventually_map]
    exact he

/-- This compares estimates for every equation at all nearby centres, not
just the equation or the punctured filter at the original centre. -/
theorem weight_restrict_iff (hW : W ∈ 𝓝 y) (s : OffOn D U → E) :
    C.Weight s y ↔ (C.restrictDomain i).Weight (s ∘ OffOn.incl i) y := by
  have hw : ∀ᶠ z in 𝓝 y, W ∈ 𝓝 z := eventually_eventually_nhds.mpr hW
  unfold Weight
  refine and_congr ?_ ?_
  · rw [← map_punctOn_incl D hW i, eventually_map]
    apply eventually_congr
    filter_upwards [((punct_nhds D y).comp (punctOn_val D y W)).eventually hw] with p hp
    exact C.liftAt_restrict_iff i (p := p) hp s
  · apply eventually_congr
    filter_upwards [hw] with z hz
    exact forall_congr' fun a ↦ Slow.off_shrink_iff a hz i (fun p ↦ ‖C.metric p (s p)‖)

/-- Restriction of the filtered germ over the unchanged analytic local ring. -/
def restrictStalk (hW : W ∈ 𝓝 y) : C.stalk y →ₗ[HolOs y] (C.restrictDomain i).stalk y where
  toFun g := ⟨g.val.compTendsto _ (show Tendsto (OffOn.incl i) (punctOn D y W)
      (punctOn D y U) from (map_punctOn_incl D hW i).le), by
    obtain ⟨s, hs, he⟩ := g.property
    rw [← he, Germ.coe_compTendsto]
    exact ⟨_, (C.weight_restrict_iff i hW s).mp hs, rfl⟩⟩
  map_add' := by
    rintro ⟨_, s, _, rfl⟩ ⟨_, t, _, rfl⟩
    rfl
  map_smul' := by
    rintro a ⟨_, s, _, rfl⟩
    rfl

/-- No choice of extension survives on the stalk. -/
def restrictStalkEquiv (hW : W ∈ 𝓝 y) : C.stalk y ≃ₗ[HolOs y] (C.restrictDomain i).stalk y := by
  refine LinearEquiv.ofBijective (C.restrictStalk i hW) ⟨?_, ?_⟩
  · rintro ⟨_, s, _, rfl⟩ ⟨_, t, _, rfl⟩ he
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    rw [← map_punctOn_incl D hW i]
    have he' : (↑(s ∘ OffOn.incl i) : Germ (punctOn D y W) E) = ↑(t ∘ OffOn.incl i) :=
      congrArg Subtype.val he
    have hst := Germ.coe_eq.mp he'
    exact hst
  · rintro ⟨_, t, ht, rfl⟩
    obtain ⟨s, rfl⟩ := extend_off i t
    exact ⟨⟨↑s, s, (C.weight_restrict_iff i hW s).mpr ht, rfl⟩, rfl⟩

theorem restrictStalkEquiv_apply (hW : W ∈ 𝓝 y) (g : C.stalk y) :
    (C.restrictStalkEquiv i hW g).val =
      g.val.compTendsto (OffOn.incl i) (lc := punctOn D y W) (map_punctOn_incl D hW i).le := rfl

theorem restrictStalkEquiv_trans {T : Set Y.ratPt} (hW : W ∈ 𝓝 y) (j : T ⊆ W) (hT : T ∈ 𝓝 y) :
    (C.restrictStalkEquiv i hW).trans ((C.restrictDomain i).restrictStalkEquiv j hT) =
      C.restrictStalkEquiv (j.trans i) hT := by
  apply LinearEquiv.ext
  rintro ⟨_, s, _, rfl⟩
  rfl

/-- The stalk identifications preserve and reflect regular families. It
suffices to identify the two families on a neighbourhood of the centre. -/
theorem regAt_restrict_iff {s : C.toMod.Raw} {t : (C.restrictDomain i).toMod.Raw}
    (he : ∀ᶠ z in 𝓝 y, ∃ hz : W ∈ 𝓝 z, C.restrictStalkEquiv i hz (s z) = t z) :
    C.toMod.RegAt y s ↔ (C.restrictDomain i).toMod.RegAt y t := by
  rw [C.regAt_iff, (C.restrictDomain i).regAt_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v ∘ OffOn.incl i, ?_⟩
    filter_upwards [he, hv] with z hz h
    obtain ⟨hw, eq⟩ := hz
    rw [← eq, restrictStalkEquiv_apply, ← h, Germ.coe_compTendsto]
  · rintro ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := extend_off i v
    refine ⟨w, ?_⟩
    filter_upwards [he, hv] with z hz h
    obtain ⟨hw, eq⟩ := hz
    obtain ⟨a, _, ha⟩ := (s z).property
    rw [← eq, restrictStalkEquiv_apply, ← ha, Germ.coe_compTendsto] at h
    rw [← ha, Germ.coe_eq, ← map_punctOn_incl D hw i]
    have hwa := Germ.coe_eq.mp h
    exact hwa

end Positive.Active.Deng.FilteredReadings

open Module Q478.Twelve.PolarizedDifferential
namespace Positive.Active.Deng

/-- In a finite dimensional space, weakly holomorphic sections are weakly
holomorphic on a common neighbourhood, simultaneously for all probes. -/
private theorem eventually_hol_probes {X E ι : Type} [TopologicalSpace X] [Plots X]
    [AddCommGroup E] [Module ℂ E] [Fintype ι] (b : Basis ι ℂ E) {p : X} {v : X → E}
    (hv : ∀ l : Dual ℂ E, HolAt (fun q ↦ l (v q)) p) :
    ∀ᶠ q in 𝓝 p, ∀ l : Dual ℂ E, HolAt (fun t ↦ l (v t)) q := by
  have hh : ∀ᶠ q in 𝓝 p, ∀ i, HolAt (fun t ↦ b.coord i (v t)) q :=
    eventually_all.mpr fun i ↦ (hv (b.coord i)).eventually
  filter_upwards [hh] with q hq l
  have he : (fun t ↦ l (v t)) = fun t ↦ ∑ i, b.coord i (v t) * l (b i) := by
    funext t
    simpa only [Basis.coord_apply, map_sum, map_smul, smul_eq_mul] using
      (congrArg l (b.sum_repr (v t))).symm
  rw [he]
  exact RegAt.sum fun i _ ↦ (hq i).mul regAt_const

/-- A tangent field whose components in one chart are holomorphic differentiates
all holomorphic scalar germs holomorphically. No regularity of a pointwise
choice of inverses of tangent maps is required. -/
theorem holAt_derHol_of_coordinates {X : Type} [TopologicalSpace X] [Plots X] {d : ℕ}
    {p : X} {φ : X → Cn d} (hφ : HolIsoAt φ p) {w : (q : X) → Tg q}
    (hw : HolAt (fun q ↦ derHol φ q (w q)) p) {f : X → ℂ} (hf : HolAt f p) :
    HolAt (fun q ↦ derHol f q (w q)) p := by
  obtain ⟨ψ, hψ, hl, _⟩ := hφ.exists_inverse
  have hf' : HolAt f (ψ (φ p)) := by rw [show ψ (φ p) = p from hl.eq_of_nhds]; exact hf
  have hg : HolAt (f ∘ ψ) (φ p) := hf'.comp hψ
  have ha (i : Fin d) : AnalyticAt ℂ (fun t : Cn d ↦ fderiv ℂ (f ∘ ψ) t (Pi.single i 1)) (φ p) :=
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Cn d)).analyticAt _).comp hg.analyticAt.fderiv
  have hh : HolAt (fun q ↦ ∑ i, derHol φ q (w q) i * fderiv ℂ (f ∘ ψ) (φ q) (Pi.single i 1)) p :=
    RegAt.sum fun i _ ↦ (regAt_pi.mp hw i).mul ((holAt_iff.mpr (ha i)).comp hφ.holAt)
  refine hh.congr ?_
  filter_upwards [hφ.eventually, hφ.holAt.continuousAt.eventually hg.eventually,
    (hl.fun_comp f).eventuallyEq_nhds] with q hq hgq he
  have e : (fun t ↦ (f ∘ ψ) (φ t)) =ᶠ[𝓝 q] f := he
  have hd := derHol_fun hgq hq.holAt (w q)
  rw [derHol_congr e] at hd
  rw [hd]
  have hu : (∑ i, derHol φ q (w q) i • (Pi.single i 1 : Cn d)) = derHol φ q (w q) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fderiv ℂ (f ∘ ψ) (φ q)) hu

/-- Lift the given field through a local isomorphism. Its induced derivation
on germs is holomorphic, even when the chosen inverse is only pointwise. -/
theorem exists_derHol_lift_of_coordinates {X Y : Type} [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] {d : ℕ} {p : X} {a : X → Y} (ha : HolIsoAt a p)
    {φ : Y → Cn d} (hφ : HolIsoAt φ (a p)) (u : (q : X) → Tg (a q))
    (hu : HolAt (fun q ↦ derHol φ (a q) (u q)) p) :
    ∃ w : (q : X) → Tg q, (∀ᶠ q in 𝓝 p, dHol a q (w q) = u q) ∧
      ∀ f : X → ℂ, HolAt f p → HolAt (fun q ↦ derHol f q (w q)) p := by
  let w (q : X) := Function.invFun (dHol a q) (u q)
  have he : ∀ᶠ q in 𝓝 p, dHol a q (w q) = u q :=
    ha.eventually.mono fun q hq ↦ Function.rightInverse_invFun hq.bijective_dHol.2 (u q)
  refine ⟨w, he, fun f hf ↦ holAt_derHol_of_coordinates (hφ.comp ha) (w := w) ?_ hf⟩
  refine hu.congr ?_
  filter_upwards [he, ha.holAt.eventually, ha.holAt.continuousAt.eventually hφ.holAt.eventually]
    with q hq haq hφq
  rw [← hq]
  exact derHol_dHol hφq haq (w q)

open TensorGrading in
/-- Holomorphy of the representative obtained by differentiating in a
holomorphic direction is checked on finitely many *fixed* coordinates. -/
private theorem hol_tensorDerHol {ι V X : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [TopologicalSpace X] [Plots X] {p : X}
    {v : X → PiTensorProduct ℂ (fun _ : ι ↦ V)} {w : (q : X) → Tg q}
    (hv : ∀ l : Dual ℂ (PiTensorProduct ℂ (fun _ : ι ↦ V)), HolAt (fun q ↦ l (v q)) p)
    (hw : ∀ f : X → ℂ, HolAt f p → HolAt (fun q ↦ derHol f q (w q)) p)
    (l : Dual ℂ (PiTensorProduct ℂ (fun _ : ι ↦ V))) :
    HolAt (fun q ↦ l (tensorDerHol v q (w q))) p := by
  classical
  let b := Basis.piTensorProduct (fun _ : ι ↦ finBasis ℂ V)
  simp only [tensorDerHol, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul,
    smul_eq_mul]
  exact RegAt.sum fun i _ ↦ (hw _ (hv (b.coord i))).mul regAt_const

end Positive.Active.Deng

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)

open PolyDisc
open Metric LocalFrames
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
open Deng OAI.NumberTheory.Transcendence.PeriodRelations.Picard
local notation "𝓘" => r.ResolvedPluckerChart h D
open Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower Deng.MetricCocycle
open scoped Deng.FilteredReadings
local notation "S₊" => Finset.Ioc (0 : ℤ) (2 * width M)
local notation "E₀" => chartSpace G b F.A F.q F.i₀
variable (n : ℕ) (k : ℤ)
local notation "u₊" => r.graphGradeRanks h
local notation "w₊" => weight (S₊)
local notation "σ₊" => sizeAt n (w₊) (u₊)
local notation "T₊" => Factors n (w₊) (u₊)
local notation "Δ" => D.boundary.divisor
local notation "C₊" => r.positiveCocycle h D
local notation "E₊" => Flat (σ₊) E₀

variable {U : Set D.Z.ratPt}
local notation "Cᵈ" => r.degreeReadings h D n k U
local notation "C₋" => r.degreeReadings h D n (k-1) U
open Deng.GraphReadChart Deng.TensorGrading ImmersedPolarized Q478.Twelve.PolarizedDifferential

section Restriction
variable {W : Set D.Z.ratPt} {y : D.Z.ratPt} (i : W ⊆ U)

/-- The anchor and metric depend on the point of the sheet, not its open set. -/
theorem degreeReadings_restrict : (Cᵈ).restrictDomain i = r.degreeReadings h D n k W := rfl

/-- Comparison for different representatives on the two domains. -/
theorem degreeReadings_liftAt_restrict_iff {p : OffOn Δ W} (hp : W ∈ 𝓝 p.val.val)
    {s : OffOn Δ U → E₊} {t : OffOn Δ W → E₊} (he : s ∘ OffOn.incl i =ᶠ[𝓝 p] t) :
    (Cᵈ).LiftAt s (OffOn.incl i p) ↔ (r.degreeReadings h D n k W).LiftAt t p := by
  rw [(Cᵈ).liftAt_restrict_iff i hp, r.degreeReadings_restrict h D n k i]
  exact ⟨fun hs ↦ hs.congr he, fun ht ↦ ht.congr he.symm⟩

theorem degreeReadings_weight_restrict_iff (hW : W ∈ 𝓝 y)
    {s : OffOn Δ U → E₊} {t : OffOn Δ W → E₊} (he : s ∘ OffOn.incl i =ᶠ[punctOn Δ y W] t) :
    (Cᵈ).Weight s y ↔ (r.degreeReadings h D n k W).Weight t y := by
  rw [(Cᵈ).weight_restrict_iff i hW, r.degreeReadings_restrict h D n k i]
  exact ⟨fun hs ↦ hs.congr he, fun ht ↦ ht.congr he.symm⟩

/-- The graded zero-weight stalks are canonically identified also at boundary points. -/
def degreeReadings_restrictEquiv (hW : W ∈ 𝓝 y) :
    (Cᵈ).stalk y ≃ₗ[HolOs y] (r.degreeReadings h D n k W).stalk y :=
  (Cᵈ).restrictStalkEquiv i hW

theorem degreeReadings_restrictEquiv_apply (hW : W ∈ 𝓝 y) (g : (Cᵈ).stalk y) :
    (r.degreeReadings_restrictEquiv h D n k i hW g).val =
      g.val.compTendsto (OffOn.incl i) (lc := punctOn Δ y W) (map_punctOn_incl Δ hW i).le := rfl

theorem degreeReadings_regAt_restrict_iff {s : (Cᵈ).toMod.Raw}
    {t : (r.degreeReadings h D n k W).toMod.Raw}
    (he : ∀ᶠ z in 𝓝 y, ∃ hz : W ∈ 𝓝 z, r.degreeReadings_restrictEquiv h D n k i hz (s z) = t z) :
    (Cᵈ).toMod.RegAt y s ↔ (r.degreeReadings h D n k W).toMod.RegAt y t :=
  (Cᵈ).regAt_restrict_iff i (s := s) (t := t) he

end Restriction

namespace ResolvedPluckerChart
open private hol_chartFlag from DengGraphReadChart
open private hol_matrix_apply from DengWeightHiggs
variable {r h D} (I : r.ResolvedPluckerChart h D) {p : OffOn D.boundary.divisor U}

/-- Intertwining in a single flat marking; no differentiability of the
choice of anchor or of the moving Hodge projection is used. -/
theorem degree_readingEquiv_higgs (hi : p.val.val ∈ I.domain) (u : Tg p.val.val) (z : E₊) :
    I.readingEquiv n p (r.readingHiggs h D n (U := U) p u z) =
      tensorHiggs (T₊) (differential I.patch.flag p.val.val u) (I.readingEquiv n p z) := by
  have he := I.read_higgs n (p := p) (U := U) hi u z
  rw [← I.readingEquiv_eq n hi] at he
  exact he

/-- For any fixed input representative in one marking, the only output
identity to check is the filtered derivative identity in that marking. -/
theorem degree_higgs_liftAt_iff_one (u : (q : OffOn D.boundary.divisor U) → Tg q.val.val)
    (hi : p.val.val ∈ I.domain)
    {s v : OffOn Δ U → E₊}
    (he : ∀ᶠ q in 𝓝 p, (Cᵈ).proj I q (v q) = I.readingEquiv n q (s q)) :
    (C₋).LiftAt (fun q ↦ r.readingHiggs h D n (U := U) q (u q) (s q)) p ↔
      ∃ w : OffOn Δ U → E₊, (∀ l : Dual ℂ (E₊), HolAt (fun q ↦ l (w q)) p) ∧
        ∀ᶠ q in 𝓝 p, w q ∈ (C₋).step I q ∧ (C₋).proj I q (w q) =
          tensorHiggs (T₊) (differential I.patch.flag q.val.val (u q)) ((Cᵈ).proj I q (v q)) := by
  rw [I.degree_liftAt_iff_one n (k-1) hi]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  apply eventually_congr
  filter_upwards [he, (hol_val_val p).continuousAt.eventually
    (I.open_domain.eventually_mem hi)] with q hq hqi
  rw [I.degree_readingEquiv_higgs n hqi, hq]

section Direction
variable (u : (q : OffOn D.boundary.divisor U) → Tg q.val.val)
local notation "∂₊" => tensorDerHol (ι := T₊) (V := E₀) (X := OffOn Δ U)

/-- The pointwise filtered derivative, applied to a single input lift in a
single marking, gives a *germ* of lifts in the lower degree. Only the scalar
derivation on the open part has to preserve holomorphic germs. -/
theorem degree_higgs_liftAt_of_derivation (hi : p.val.val ∈ I.domain) (hU : U ∈ 𝓝 p.val.val)
    (w : (q : OffOn Δ U) → Tg q)
    (he : ∀ᶠ q in 𝓝 p, dHol (fun z : OffOn Δ U ↦ z.val.val) q (w q) = u q)
    (hw : ∀ f : OffOn Δ U → ℂ, HolAt f p → HolAt (fun q ↦ derHol f q (w q)) p)
    {s : OffOn Δ U → E₊} (hs : (Cᵈ).LiftAt s p) :
    (C₋).LiftAt (fun q ↦ r.readingHiggs h D n (U := U) q (u q) (s q)) p := by
  obtain ⟨v, hv, ht⟩ := hs I hi
  have hnear := (hol_val_val p).continuousAt.eventually (I.open_domain.eventually_mem hi)
  have hm : ∀ᶠ q in 𝓝 p, v q ∈ (Cᵈ).step I q := by
    filter_upwards [ht, hnear] with q hq hqi
    exact (hq hqi).1
  have hv' := eventually_hol_probes (Basis.piTensorProduct (fun _ : T₊ ↦ finBasis ℂ E₀)) (v := v) hv
  have hU' : ∀ᶠ q in 𝓝 p, U ∈ 𝓝 q.val.val :=
    (hol_val_val p).continuousAt.eventually (eventually_eventually_nhds.mpr hU)
  refine (I.degree_liftAt_iff_one n (k-1) hi _).mpr
    ⟨fun q ↦ (∂₊) v q (w q), hol_tensorDerHol (ι := T₊) (V := E₀) (v := v) (w := w) hv hw, ?_⟩
  filter_upwards [he, ht, hnear, hm.eventually_nhds, hv', hU'] with q heq htq hqi hmq hvq huq
  have hd := I.degree_lift_derivative n (U := U) (p := q) (k := k) (v := v) (z := s q)
    hqi huq hvq hmq (htq hqi).2 (w q)
  rw [heq] at hd
  exact ⟨hd.1, hd.2.trans (LinearMap.congr_fun (I.readingEquiv_eq n hqi) _).symm⟩

/-- It suffices to know the components of the tangent field in one ordinary
coordinate chart. In particular no holomorphic splitting of the flag or
holomorphic dependence of the metric projection is assumed. -/
theorem degree_higgs_liftAt_of_coordinates (hi : p.val.val ∈ I.domain) (hU : U ∈ 𝓝 p.val.val)
    {d : ℕ} {φ : D.Z.ratPt → Cn d} (hφ : HolIsoAt φ p.val.val)
    (hu : HolAt (fun q ↦ derHol φ q.val.val (u q)) p)
    {s : OffOn Δ U → E₊} (hs : (Cᵈ).LiftAt s p) :
    (C₋).LiftAt (fun q ↦ r.readingHiggs h D n (U := U) q (u q) (s q)) p := by
  have ha := OffOn.holIsoAt_val_val (p := p) D.active_snc.isClosed hU
  obtain ⟨w, he, hw⟩ := exists_derHol_lift_of_coordinates ha hφ u hu
  exact I.degree_higgs_liftAt_of_derivation n k u hi hU w he hw hs

end Direction

section Matrix
variable (u : (q : OffOn D.boundary.divisor U) → Tg q.val.val)
variable {B : Flag I.model} {κ κ' : Type} [Fintype κ] [Fintype κ']
    (g : Basis κ ℂ (I.degreePiece n k B)) (g' : Basis κ' ℂ (I.degreePiece n (k-1) B))

/-- The operator in two fixed central bases, expressed purely in terms of
one period flag, its differential and the two graph trivializations. -/
def degreeHiggsMatrix (q : OffOn Δ U) : (κ → ℂ) →ₗ[ℂ] (κ' → ℂ) :=
  (GraphReadChart.encode g' (I.patch.flag q.val.val)).comp
    ((tensorHiggs (T₊) (differential I.patch.flag q.val.val (u q))).comp
      (GraphReadChart.decode g (I.patch.flag q.val.val)))

/-- The matrix is the actual Higgs contraction, not an auxiliary action. -/
theorem degreeHiggsMatrix_apply (hi : p.val.val ∈ I.domain) (t : κ → ℂ) :
    I.degreeHiggsMatrix n k u g g' p t = I.degreeEncodeChart n (k-1) g' p
      (r.readingHiggs h D n (U := U) p (u p) (I.degreeDecodeChart n k g p t)) := by
  have he := I.degree_readingEquiv_higgs n (U := U) (p := p) hi (u p) (I.degreeDecodeChart n k g p t)
  have hd := I.read_degreeDecodeChart n k g p t
  exact congrArg (GraphReadChart.encode g' (I.patch.flag p.val.val))
    (he.trans (congrArg (tensorHiggs (T₊) (differential I.patch.flag p.val.val (u p))) hd)).symm

/-- For a given lift only the scalar coordinates of the *product* have to
be checked. Membership in the target grade follows from transversality. -/
theorem degree_higgs_liftAt_iff_product (hi : p.val.val ∈ I.domain)
    (hb : I.patch.flag p.val.val ∈ B.hood) {s : OffOn Δ U → E₊} (hs : (Cᵈ).LiftAt s p) :
    (C₋).LiftAt (fun q ↦ r.readingHiggs h D n (U := U) q (u q) (s q)) p ↔
      ∀ j', HolAt (fun q ↦ I.degreeHiggsMatrix n k u g g' q
        (I.degreeEncodeChart n k g q (s q)) j') p := by
  have hm := ((I.degree_liftAt_iff_coordinates n k g hi hb s).mp hs).1
  rw [I.degree_liftAt_iff_coordinates n (k-1) g' hi hb, and_iff_right
    (hm.mono fun q hq ↦ r.readingHiggs_mem h D n (U := U) (p := q) (k := k) hq (u q))]
  refine forall_congr' fun j' ↦ ?_
  have he : (fun q ↦ I.degreeEncodeChart n (k-1) g' q
      (r.readingHiggs h D n (U := U) q (u q) (s q)) j') =ᶠ[𝓝 p]
      fun q ↦ I.degreeHiggsMatrix n k u g g' q (I.degreeEncodeChart n k g q (s q)) j' := by
    filter_upwards [hm, (hol_val_val p).continuousAt.eventually (I.open_domain.eventually_mem hi),
      (hol_chartFlag I hi).continuousAt.eventually (B.open_hood.eventually_mem hb)] with q hq hqi hqb
    have hm' := I.degreeHiggsMatrix_apply n k u g g' (p := q) hqi (I.degreeEncodeChart n k g q (s q))
    have hd := I.degreeDecodeChart_encodeChart n k g (p := q) (z := s q) hqi hqb hq
    exact congrFun (hm'.trans (congrArg (I.degreeEncodeChart n (k-1) g' q)
      (congrArg (r.readingHiggs h D n (U := U) q (u q)) hd))).symm j'
  exact ⟨fun hf ↦ hf.congr he, fun hf ↦ hf.congr he.symm⟩

/-- Preservation of *all* liftable germs is equivalent to finitely many
scalar holomorphy tests. This includes zero-dimensional source or target. -/
theorem degree_higgs_liftAt_iff_entries [DecidableEq κ] (hi : p.val.val ∈ I.domain)
    (hb : I.patch.flag p.val.val ∈ B.hood) :
    (∀ s : OffOn Δ U → E₊, (Cᵈ).LiftAt s p →
      (C₋).LiftAt (fun q ↦ r.readingHiggs h D n (U := U) q (u q) (s q)) p) ↔
      ∀ i j', HolAt (fun q ↦ I.degreeHiggsMatrix n k u g g' q (Pi.single i 1) j') p := by
  constructor
  · intro ha i j'
    have hv := (I.degree_liftAt_decodeChart_iff n k g hi hb
      (fun _ ↦ Pi.single i 1)).mpr fun _ ↦ regAt_const
    refine (I.degree_hol_encodeChart n (k-1) g' hi hb (ha _ hv) j').congr ?_
    filter_upwards [(hol_val_val p).continuousAt.eventually (I.open_domain.eventually_mem hi)] with q hq
    exact congrFun (I.degreeHiggsMatrix_apply n k u g g' hq (Pi.single i 1)).symm j'
  · intro ha s hs
    apply (I.degree_higgs_liftAt_iff_product n k u g g' hi hb hs).mpr
    exact hol_matrix_apply (A := I.degreeHiggsMatrix n k u g g')
      (s := fun q ↦ I.degreeEncodeChart n k g q (s q)) ha (I.degree_hol_encodeChart n k g hi hb hs)

/-- Holomorphic tangent components imply holomorphic entries of the actual
matrix in fixed graded bases, without any regularity assumption on a moving
Hodge projection. -/
theorem degreeHiggsMatrix_holAt [DecidableEq κ] (hi : p.val.val ∈ I.domain)
    (hb : I.patch.flag p.val.val ∈ B.hood) (hU : U ∈ 𝓝 p.val.val)
    {d : ℕ} {φ : D.Z.ratPt → Cn d} (hφ : HolIsoAt φ p.val.val)
    (hu : HolAt (fun q ↦ derHol φ q.val.val (u q)) p) :
    ∀ i j', HolAt (fun q ↦ I.degreeHiggsMatrix n k u g g' q (Pi.single i 1) j') p :=
  (I.degree_higgs_liftAt_iff_entries n k u g g' hi hb).mp
    fun _ hs ↦ I.degree_higgs_liftAt_of_coordinates n k u hi hU hφ hu hs

end Matrix
end ResolvedPluckerChart

section OpenPart
open Deng.BlockRead Deng.FilteredReadings.Coframe
variable {p : OffOn D.boundary.divisor U}

/-- Liftability is an open condition for the actual sheaf of graded readings. -/
theorem degreeReadings_liftAt_eventually {s : OffOn Δ U → E₊} (hs : (Cᵈ).LiftAt s p) :
    ∀ᶠ q in 𝓝 p, (Cᵈ).LiftAt s q := by
  let I : 𝓘 := (C₊).anchor p.val
  have hi : p.val.val ∈ I.domain := (C₊).mem_anchor p.val
  obtain ⟨v, hv, ht⟩ := (I.degree_liftAt_iff_one n k hi s).mp hs
  have hv' := eventually_hol_probes (Basis.piTensorProduct (fun _ : T₊ ↦ finBasis ℂ E₀)) (v := v) hv
  filter_upwards [hv', ht.eventually_nhds,
    (hol_val_val p).continuousAt.eventually (I.open_domain.eventually_mem hi)] with q hvq htq hq
  exact (I.degree_liftAt_iff_one n k hq s).mpr ⟨v, hvq, htq⟩

/-- Away from the boundary the weight condition is exactly the single germ
condition, without any residual neighbourhood or metric estimate. -/
theorem degreeReadings_weight_iff_liftAt (p : OffOn Δ U) (s : OffOn Δ U → E₊) :
    (Cᵈ).Weight s p.val.val ↔ (Cᵈ).LiftAt s p := by
  rw [r.degreeReadings_weight_iff_lift_off h D n k p s]
  exact ⟨fun hs ↦ hs.self_of_nhds, r.degreeReadings_liftAt_eventually h D n k⟩

/-- Actual stored contraction, with no period chart in the hypotheses. -/
theorem readingHiggs_liftAt_of_coordinates (u : (q : OffOn Δ U) → Tg q.val.val)
    (hU : U ∈ 𝓝 p.val.val) {d : ℕ} {φ : D.Z.ratPt → Cn d} (hφ : HolIsoAt φ p.val.val)
    (hu : HolAt (fun q ↦ derHol φ q.val.val (u q)) p)
    {s : OffOn Δ U → E₊} (hs : (Cᵈ).LiftAt s p) :
    (C₋).LiftAt (fun q ↦ r.readingHiggs h D n (U := U) q (u q) (s q)) p :=
  ((C₊).anchor p.val).degree_higgs_liftAt_of_coordinates n k u ((C₊).mem_anchor p.val) hU hφ hu hs

variable {d : ℕ} {w : Fin d → D.Z.X.Raw}

/-- For an actual logarithmic coordinate direction the scalar derivation
condition follows from the coframe, also in unit directions. -/
theorem readingHiggs_liftAt_logAxis (hU : U ∈ 𝓝 p.val.val) (hw : p.val.val ∈ logFrameLocus Δ w)
    (i : Fin d) {s : OffOn Δ U → E₊} (hs : (Cᵈ).LiftAt s p) :
    (C₋).LiftAt (fun q ↦ r.readingHiggs h D n (U := U) q (logAxis w q.val.val i) (s q)) p := by
  let a := fun q : OffOn Δ U ↦ q.val.val
  have ha : HolIsoAt a p := OffOn.holIsoAt_val_val (p := p) D.active_snc.isClosed hU
  have hφ : HolIsoAt (logFrameCoords w) (a p) := holIsoAt_logFrame w hw
  let I : 𝓘 := (C₊).anchor p.val
  have hi : p.val.val ∈ I.domain := (C₊).mem_anchor p.val
  refine I.degree_higgs_liftAt_of_derivation n k (fun q ↦ logAxis w q.val.val i) hi hU
    (fun q ↦ axisIn (logFrameCoords w ∘ a) q i) ?_ (fun _ hf ↦ holAt_derHol_axisIn (hφ.comp ha) hf i) hs
  filter_upwards [ha.eventually, ha.holAt.continuousAt.eventually
    ((isOpen_logFrameLocus D.active_snc w).eventually_mem hw)] with q hq hwq
  exact dHol_axisIn hq hwq i

/-- The full analytic input to `readingHiggs_actionNear` for each of the
actual logarithmic directions, simultaneously at every nearby open point. -/
theorem readingHiggs_liftAt_logAxis_near {y : D.Z.ratPt} (hU : U ∈ 𝓝 y)
    (hw : y ∈ logFrameLocus Δ w) (i : Fin d) :
    ∀ᶠ p in punctOn Δ y U, ∀ s, (Cᵈ).LiftAt s p →
      (C₋).LiftAt (fun q ↦ r.readingHiggs h D n (U := U) q (logAxis w q.val.val i) (s q)) p := by
  have ht := (punct_nhds Δ y).comp (punctOn_val Δ y U)
  have hv : ∀ᶠ z in 𝓝 y, U ∈ 𝓝 z := eventually_eventually_nhds.mpr hU
  filter_upwards [ht.eventually hv, ht.eventually ((isOpen_logFrameLocus D.active_snc w).eventually_mem hw)]
    with p hp hw' s hs
  exact r.readingHiggs_liftAt_logAxis h D n k (p := p) hp hw' i hs

end OpenPart
end SelectedFrame.Restriction
end Positive.Active
end
