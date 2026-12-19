import FinitePatchShrink
import ImmersedPolarized
import PureFrameTate
import RegularCover

/-! # Local sheets of a refined quotient and the original atlas (§4.2)

The finite patch and its selected frames are fixed before shrinking.  The
comparison acts on the original frame bundle, above the actual point of the
original quotient.  No new orbit map or choice of lifts is needed.

`ImmersedPatch.exists_variation_shrink` is the entry point for actual
period-domain lifts. `SelectedFrame.Sheet.transition` compares even two
independent refinements, and `SelectedFrame.FlatSheet.effective_at` reads the
local effective flags on the chosen descent in fixed linear coordinates.
-/
noncomputable section
open Filter Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Hodge.PeriodTransport
open scoped TensorProduct
open Q478.Hodge.HodgeGrading Q478.Twelve.CentralPolarization
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec ImmersedPatch.immersed
  FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et FinitePatch.sm FinitePatch.qp
  FinitePatch.fin FinitePatch.irr FinitePatch.aff FinitePatch.smT FinitePatch.affT
  FinitePatch.Shrink.baseOpen FinitePatch.Shrink.chartOpen
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}

/-- Restrict only the window of an immersed comparison. -/
def ImmersedPatch.shrink (I : ImmersedPatch J₀) (K : I.patch.Shrink) : ImmersedPatch J₀ :=
  { I with patch := K.patch, immersed := K.immersion I.f }

namespace SelectedFrame
variable (F : SelectedFrame G H L f P) (K : P.Shrink)

/-- Restriction keeps the original connected charts, chosen germs and frame bundle. -/
def shrink : SelectedFrame G H L f K.patch := by
  let Q := K.patch
  let B : Window J.source J.target Q.T.ratPt Q.O.ratPt :=
    ⟨Q.g.pt,Q.v.pt,Q.v.continuous_pt _,HolIsoAt.isLocalHomeomorph Q.g.holIsoAt_pt,
      Q.g.ac_surjective,Q.orbit.orbit⟩
  have op : IsOpenMap B.obj := (Q.v.isOpenEmbedding_pt _).isOpenMap
  have respect : B.RespectsArrows :=
    J.respectsArrows_of_hasAction Q.v Q.g Q.orbit.action B rfl rfl
  refine ⟨B,rfl,rfl,op,respect,F.A,F.q,F.mem,F.opened,F.connected,F.sub,F.eq,
    F.horizontal,F.immersion,F.discrete,F.period ∘ K.j.pt,?_,F.i₀,F.C⟩
  intro i y hy
  have ho : F.B.obj (K.u.pt y) = B.obj y := by
    rw [F.obj, ← SFT.pt_comp, ← K.v_eq]
  have hb : F.B.base (K.u.pt y) = K.j.pt (B.base y) := by
    rw [F.base, ← SFT.pt_comp, K.comm, SFT.pt_comp]
  have h := F.lift i (K.u.pt y) (by rwa [ho])
  rw [ho,hb] at h
  exact h

theorem shrink_cover : (F.shrink K).C = F.C := rfl

theorem shrink_period : (F.shrink K).period = F.period ∘ K.j.pt := rfl

/-- A sheet of the refined finite cover with its image in a chosen original chart. -/
structure Sheet where
  i : J.obj.ratPt
  c : Chart K.patch.T.ratPt K.patch.O.ratPt
  etale : ⇑c = K.patch.g.pt
  sub : c.source ⊆ K.patch.v.pt ⁻¹' F.A i

namespace Sheet
variable {F K} (D : F.Sheet K)

/-- A lift into the original window, before applying its atlas inclusion. -/
def up : K.patch.O.ratPt → P.T.ratPt := K.u.pt ∘ D.c.symm

/-- The same lift into the normalized atlas. -/
def atlas : K.patch.O.ratPt → J.obj.ratPt := K.patch.v.pt ∘ D.c.symm

/-- The representative of the original period map on this local sheet. -/
def period : K.patch.O.ratPt → Flag M := F.q D.i ∘ D.atlas

variable {z : K.patch.O.ratPt}

theorem obj (z : K.patch.O.ratPt) : F.B.obj (D.up z) = D.atlas z := by
  rw [F.obj, up, Function.comp_apply, ← SFT.pt_comp, ← K.v_eq]
  rfl

theorem base (hz : z ∈ D.c.target) : F.B.base (D.up z) = K.j.pt z := by
  rw [F.base, up, Function.comp_apply, ← SFT.pt_comp, K.comm, SFT.pt_comp,
    ← D.etale, D.c.right_inv hz]

theorem mem (hz : z ∈ D.c.target) : D.atlas z ∈ F.A D.i := D.sub (D.c.map_target hz)

theorem lift (hz : z ∈ D.c.target) : Quotient.mk _ (D.period z) = F.period (K.j.pt z) := by
  have h := F.lift D.i (D.up z) (by rw [D.obj]; exact D.mem hz)
  rw [D.obj, D.base hz] at h
  exact h

theorem holIsoAt_atlas (hz : z ∈ D.c.target) : HolIsoAt D.atlas z :=
  (K.patch.v.holIsoAt_pt _).comp (D.c.symm.holIsoAt hz)

theorem bijective_dHol_atlas (hz : z ∈ D.c.target) : Function.Bijective (dHol D.atlas z) :=
  (D.holIsoAt_atlas hz).bijective_dHol

theorem hol_q (hz : z ∈ D.c.target) : HolAt (F.q D.i) (D.atlas z) := by
  rw [F.eq]
  exact ((L (f.pt D.i)).hol_extend (F.sub D.i (D.mem hz))).comp (f.regAt_pt _)

theorem hol (hz : z ∈ D.c.target) : HolAt D.period z := by
  exact (D.hol_q hz).comp (D.holIsoAt_atlas hz).holAt

/-- Differentiating the actual representative commutes with the atlas lift. -/
theorem derivative (hz : z ∈ D.c.target) :
    dHol D.period z = (dHol (F.q D.i) (D.atlas z)).comp (dHol D.atlas z) := by
  exact dHol_comp (f := D.atlas) (D.hol_q hz) (D.holIsoAt_atlas hz).holAt

theorem injective_iff (hz : z ∈ D.c.target) :
    Function.Injective (dHol D.period z) ↔ Function.Injective (dHol (F.q D.i) (D.atlas z)) := by
  rw [D.derivative hz]
  exact Function.Injective.of_comp_iff' _ (D.bijective_dHol_atlas hz)

theorem horizontal : ChartHorizontal D.c.target D.period := by
  refine ChartHorizontal.comp (F.horizontal D.i) (F.opened D.i) ?_ (p := D.atlas)
    (fun _ hz ↦ (D.holIsoAt_atlas hz).holAt) (fun _ hz ↦ D.mem hz)
  rw [F.eq]
  exact fun _ hx ↦ ((L (f.pt D.i)).hol_extend (F.sub D.i hx)).comp (f.regAt_pt _)

private theorem isolated (z : K.patch.O.ratPt) (hz : z ∈ D.c.target) :
    ∀ᶠ w in 𝓝 z, D.period w = D.period z → w = z := by
  obtain ⟨U,hu,hinj⟩ := (D.holIsoAt_atlas hz).holImmersionAt.injOn
  have h := isolated_of_discrete_lift (F.opened D.i) (F.discrete D.i) (D.mem hz)
  filter_upwards [hu, (D.holIsoAt_atlas hz).holAt.continuousAt.eventually h] with w hw eq
  exact fun e ↦ hinj hw (mem_of_mem_nhds hu) (eq e)

theorem immersion : ChartImmersion D.c.target D.period :=
  ChartHorizontal.immersion D.horizontal D.c.open_target D.isolated

theorem good_open_dense :
    let good := {z | z ∈ D.c.target ∧ Function.Injective (dHol D.period z)}
    IsOpen good ∧ D.c.target ⊆ closure good :=
  flag_injective_dHol_open_dense D.c.open_target
    (fun z _ ↦ ⟨_, K.patch.O.π.hasDim_an z⟩) (fun _ hz ↦ D.hol hz) D.isolated

/-- Restriction in the quotient leaves the actual representatives unchanged. -/
def restrict (A : Set K.patch.O.ratPt) : F.Sheet K where
  i := D.i
  c := (D.c.symm.restr A).symm
  etale := D.etale
  sub := by
    change (D.c.symm.restr A).target ⊆ _
    rw [RegChart.restr_target]
    exact fun _ h ↦ D.sub h.1

theorem restrict_target {A : Set K.patch.O.ratPt} (ha : IsOpen A) (hs : A ⊆ D.c.target) :
    (D.restrict A).c.target = A := by
  change (D.c.symm.restr A).source = A
  rw [RegChart.restr_source, ha.interior_eq]
  exact inter_eq_self_of_subset_right hs

/-- The open immersion into the normalized atlas is one biholomorphic
chart, with no extra shrinking on the source. -/
private def atlasInclusion (Q : FinitePatch J) : Chart Q.T.ratPt J.obj.ratPt := by
  have := ret_ratPt_connected Q.O
  have : Nonempty Q.T.ratPt := Q.g.ac_surjective.nonempty
  let v : Q.T.ratPt → J.obj.ratPt := Q.v.pt
  have hv : Topology.IsOpenEmbedding v := Q.v.isOpenEmbedding_pt _
  let w := Function.invFun v
  have hw : Function.LeftInverse w v := Function.leftInverse_invFun hv.injective
  let e : PartialEquiv Q.T.ratPt J.obj.ratPt := {
    toFun := v
    invFun := w
    source := univ
    target := range v
    map_source' := fun x _ ↦ mem_range_self x
    map_target' := fun _ _ ↦ trivial
    left_inv' := fun x _ ↦ hw x
    right_inv' := by rintro _ ⟨x,rfl⟩; exact congrArg v (hw x) }
  refine RegChart.ofPartialEquiv e isOpen_univ hv.isOpen_range (fun x _ ↦ Q.v.regAt_pt x) ?_
  rintro _ ⟨x,rfl⟩
  exact ((Q.v.holIsoAt_pt x).symm (r := w) (Eventually.of_forall hw)).holAt

/-- The pointwise atlas lift is the inverse of a single chart on its whole
sheet, not just an unspecified local inverse at each point. -/
def atlasChart : Chart J.obj.ratPt K.patch.O.ratPt :=
  (atlasInclusion K.patch).symm.trans D.c

theorem atlasChart_target : D.atlasChart.target = D.c.target := by
  rw [atlasChart,RegChart.trans_target]
  exact inter_eq_self_of_subset_left (fun _ _ ↦ Set.mem_univ _)

theorem atlasChart_symm : ⇑D.atlasChart.symm = D.atlas := rfl

section Hodge
variable {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)

/-- The effective centralizer flag on the quotient, still using the
stabilizer of the *original* atlas chart. -/
def flags := PureFrameTate.flagsAt h D.i ⟨D.i,F.mem D.i⟩ ∘ D.atlas

/-- Actual quotient coordinates have the horizontal effective variation
and its kernel agrees with that of the original period lift. -/
theorem variation {n : ℕ} (c : Chart K.patch.O.ratPt (Cn n)) :
    PureFrameTate.VariationOn (c.target ∩ c.symm ⁻¹' D.c.target)
      (D.period ∘ c.symm) (D.flags h ∘ c.symm) := by
  let a := D.atlasChart.trans c
  have he : a.target ∩ a.symm ⁻¹' F.A D.i = c.target ∩ c.symm ⁻¹' D.c.target := by
    have ha : a.target = c.target ∩ c.symm ⁻¹' D.c.target := by
      rw [show a = D.atlasChart.trans c from rfl,RegChart.trans_target,D.atlasChart_target]
    rw [ha]
    exact inter_eq_self_of_subset_left (fun _ hz ↦ D.mem hz.2)
  have hv := PureFrameTate.chart_variation h D.i ⟨D.i,F.mem D.i⟩ (F.opened D.i)
    (F.horizontal D.i) (F.immersion D.i) a
  rw [he] at hv
  exact hv

open ImmersedPolarized Q478.Twelve.PolarizedDifferential

theorem hol_flags (hz : z ∈ D.c.target) : HolAt (D.flags h) z := by
  obtain ⟨c,hc⟩ := K.patch.O.π.hasDim_an z
  have ht := c.map_source hc
  have hm : c.symm (c z) ∈ D.c.target := by rwa [c.left_inv hc]
  have he : HolAt (D.flags h) (c.symm (c z)) :=
    (c.symm.holIsoAt ht).regAt_comp_iff.mp ((D.variation h c).hol _ ⟨ht,hm⟩)
  rwa [c.left_inv hc] at he

/-- Equality of the two graded kernels inside the actual quotient tangent,
including points where the original period differential drops rank. -/
theorem graded_kernel (hz : z ∈ D.c.target) :
    LinearMap.ker (differential (D.flags h) z) = LinearMap.ker (differential D.period z) := by
  obtain ⟨c,hc⟩ := K.patch.O.π.hasDim_an z
  let w := c z
  have hw : w ∈ c.target := c.map_source hc
  have hm : c.symm w ∈ D.c.target := by rwa [show c.symm w = z from c.left_inv hc]
  have hv := D.variation h c
  have hh : Horizontal (fun u ↦ (D.flags h (c.symm u)).fil) w :=
    (hv.lifts w ⟨hw,hm⟩).self_of_nhds.2.1
  have hp := D.horizontal c w hw hm
  rw [← show c.symm w = z from c.left_inv hc]
  apply Submodule.ext
  intro x
  obtain ⟨v,rfl⟩ := (c.symm.holIsoAt hw).bijective_dHol.surjective x
  obtain ⟨u,rfl⟩ := (tgModel w).symm.surjective v
  rw [LinearMap.mem_ker, LinearMap.mem_ker,
    differential_chart hw (D.hol_flags h hm) hh, differential_chart hw (D.hol hm) hp,
    ← LinearMap.mem_ker, ← LinearMap.mem_ker, lowering_ker (F := D.flags h ∘ c.symm) hh,
    lowering_ker (F := D.period ∘ c.symm) hp]
  exact Iff.of_eq (congrArg (fun N ↦ u ∈ N) (hv.kernel w ⟨hw,hm⟩))

/-- A single intrinsic locus of full graded rank for the original and the
effective flags. It is open and dense on this particular quotient sheet. -/
theorem graded_open_dense :
    let good := {z | z ∈ D.c.target ∧ Function.Injective (differential (D.flags h) z)}
    IsOpen good ∧ D.c.target ⊆ closure good := by
  have he : {z | z ∈ D.c.target ∧ Function.Injective (differential (D.flags h) z)} =
      {z | z ∈ D.c.target ∧ Function.Injective (differential D.period z)} := by
    ext x
    apply and_congr_right
    intro hx
    rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, D.graded_kernel h hx]
  dsimp only
  rw [he]
  exact differential_open_dense D.c.open_target (fun x _ ↦ ⟨_,K.patch.O.π.hasDim_an x⟩)
    (fun _ hx ↦ D.hol hx) D.horizontal D.isolated

/-- At such a point the effective flag map is holomorphically immersive. -/
theorem flags_immersion (hz : z ∈ D.c.target)
    (hi : Function.Injective (differential (D.flags h) z)) : HolImmersionAt (D.flags h) z := by
  apply HolImmersionAt.of_injective_dHol_of_hasDim (K.patch.O.π.hasDim_an z) (D.hol_flags h hz)
  exact fun _ _ he ↦ hi (congrArg (graded (D.flags h z)) he)

end Hodge

section Descent
variable {Y : Type} [TopologicalSpace Y] {p : Y → P.O.ratPt}
    (Δ : F.B.Comparison F.C.Z.proj F.C.act p)

/-- Read a point of the original descended covering in the selected atlas sheet. -/
def frame (z : K.patch.O.ratPt) (hz : z ∈ D.c.target) (y : Y) (hy : p y = K.j.pt z) :
    F.C.Z.TotalSpace :=
  (Δ.fiber (D.up z) ⟨y,hy.trans (D.base hz).symm⟩).val

theorem frame_proj (hz : z ∈ D.c.target) {y : Y} (hy : p y = K.j.pt z) :
    F.C.Z.proj (D.frame Δ z hz y hy) = D.atlas z := by
  refine Eq.trans ?_ (D.obj z)
  exact (Δ.fiber (D.up z) ⟨y,hy.trans (D.base hz).symm⟩).property

/-- On an overlap both frames are related by an actual arrow, for the same
point of the original descent and without a choice of a transition matrix. -/
theorem frame_arrow (E : F.Sheet K) (hz : z ∈ D.c.target) (he : z ∈ E.c.target)
    {y : Y} (hy : p y = K.j.pt z) :
    ∃ r, J.source r = D.atlas z ∧ J.target r = E.atlas z ∧
      F.C.act r (D.frame Δ z hz y hy) = E.frame Δ z he y hy := by
  obtain ⟨r,hs,ht⟩ := F.B.overlap (D.up z) (E.up z) ((D.base hz).trans (E.base he).symm)
  exact ⟨r,hs.trans (D.obj z),ht.trans (E.obj z),Δ.arrow _ _ r hs ht y
    (hy.trans (D.base hz).symm) (hy.trans (E.base he).symm)⟩

/-- A single element of the marking group identifies both the period value
and *every* real coordinate of the frame on an overlap. -/
theorem change (E : F.Sheet K) (hz : z ∈ D.c.target) (he : z ∈ E.c.target)
    {y : Y} (hy : p y = K.j.pt z) :
    ∃ g : G, g • D.period z = E.period z ∧ ∀ v,
      (Charts.readFrame F.C.F F.C.Z E.i (E.frame Δ z he y hy) v).val =
        conjugateLinear g (Charts.readFrame F.C.F F.C.Z D.i (D.frame Δ z hz y hy) v).val := by
  obtain ⟨r,hs,ht,hr⟩ := D.frame_arrow Δ E hz he hy
  have hi : J.source r ∈ F.A D.i := hs.symm ▸ D.mem hz
  have hj : J.target r ∈ F.A E.i := ht.symm ▸ E.mem he
  obtain ⟨g,hg⟩ := F.C.charts.change _ _ _ hi hj
  have hv := hg.self_of_nhds
  rw [hs,ht] at hv
  refine ⟨g,hv,fun v ↦ ?_⟩
  rw [← hr]
  exact F.C.read_conjugate D.i E.i r hi hj _ (hs.trans (D.frame_proj Δ hz hy).symm) hg v

/-- Continuous families over the refined quotient lift continuously to the
original frame space. The parameter space can itself be a covering. -/
theorem continuous_frame {X : Type} [TopologicalSpace X]
    {a : X → K.patch.O.ratPt} (ha : Continuous a) (hs : ∀ x, a x ∈ D.c.target)
    {σ : X → Y} (hσ : Continuous σ) (h : ∀ x, p (σ x) = K.j.pt (a x)) :
    Continuous (fun x ↦ D.frame Δ (a x) (hs x) (σ x) (h x)) := by
  have cu : Continuous (fun x ↦ D.up (a x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (K.u.continuous_pt _).continuousAt.comp
      ((D.c.symm_regAt (hs x)).continuousAt.comp ha.continuousAt)
  exact Δ.cont.comp ((cu.prodMk hσ).subtype_mk (fun x ↦ (h x).trans (D.base (hs x)).symm))

/-- On a connected family the coordinates in the actual centralizer algebra
are given by a single real linear equivalence. -/
theorem readFrame_eq {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {a : X → K.patch.O.ratPt} (ha : Continuous a) (hs : ∀ x, a x ∈ D.c.target)
    {σ : X → Y} (hσ : Continuous σ) (h : ∀ x, p (σ x) = K.j.pt (a x)) (u v : X) :
    Charts.readFrame F.C.F F.C.Z D.i (D.frame Δ (a u) (hs u) (σ u) (h u)) =
      Charts.readFrame F.C.F F.C.Z D.i (D.frame Δ (a v) (hs v) (σ v) (h v)) := by
  let Z := fun x ↦ D.frame Δ (a x) (hs x) (σ x) (h x)
  have cz : Continuous Z := D.continuous_frame Δ ha hs hσ h
  have hz (x) : Z x ∈ (F.C.Z.localTriv D.i).source := by
    rw [Bundle.Trivialization.mem_source]
    change F.C.Z.proj (Z x) ∈ F.C.Z.baseSet D.i
    rw [F.C.base, show F.C.Z.proj (Z x) = D.atlas (a x) from D.frame_proj Δ (hs x) (h x)]
    exact D.mem (hs x)
  have hc : Continuous (fun x ↦ (F.C.Z.localTriv D.i (Z x)).2) :=
    ((F.C.Z.localTriv D.i).continuousOn.comp_continuous cz hz).snd
  have he := ((IsLocallyConstant.iff_continuous _).mpr hc).apply_eq_of_preconnectedSpace u v
  change (F.C.Z.localTriv D.i (Z u)).2 = (F.C.Z.localTriv D.i (Z v)).2 at he
  exact congrArg (fun g ↦ LinearEquiv.trans g (Charts.frame F.C.F D.i)) he

/-- Around any specified descended frame, refine the analytic open once more
so the section passes through that frame and is flat in the original chart. -/
theorem exists_flat_lift (hp : IsCoveringMap p) (hz : z ∈ D.c.target)
    {y : Y} (hy : p y = K.j.pt z) :
    ∃ (A : Set K.patch.O.ratPt) (_ : IsOpen A) (_ : IsConnected A) (hz' : z ∈ A)
        (sub : A ⊆ D.c.target) (σ : ↥A → Y) (_ : Continuous σ)
        (sec : ∀ w : A, p (σ w) = K.j.pt w.val),
      σ ⟨z,hz'⟩ = y ∧ ∀ w : A,
        Charts.readFrame F.C.F F.C.Z D.i (D.frame Δ w.val (sub w.property) (σ w) (sec w)) =
          Charts.readFrame F.C.F F.C.Z D.i (D.frame Δ z hz y hy) := by
  have := ret_ratPt_locallyPathConnected K.patch.O
  obtain ⟨b,hb,he⟩ := hp.isLocalHomeomorph y
  let U := D.c.target ∩ K.j.pt ⁻¹' b.target
  have hu : z ∈ U := ⟨hz,by change K.j.pt z ∈ b.target; rw [← hy,he]; exact b.map_source hb⟩
  let A := connectedComponentIn U z
  have sub : A ⊆ U := connectedComponentIn_subset _ _
  have hs : A ⊆ D.c.target := fun _ h ↦ (sub h).1
  have ho : IsOpen A :=
    (D.c.open_target.inter (b.open_target.preimage (K.j.continuous_pt _))).connectedComponentIn
  have hc : IsConnected A := isConnected_connectedComponentIn_iff.mpr hu
  have hm : z ∈ A := mem_connectedComponentIn hu
  let σ := fun w : A ↦ b.symm (K.j.pt w.val)
  have hσ : Continuous σ := b.continuousOn_symm.comp_continuous
    ((K.j.continuous_pt _).comp continuous_subtype_val) (fun w ↦ (sub w.property).2)
  have sec (w : A) : p (σ w) = K.j.pt w.val := by
    rw [he]
    exact b.right_inv (sub w.property).2
  have h0 : σ ⟨z,hm⟩ = y := by
    change b.symm (K.j.pt z) = y
    rw [← hy,he,b.left_inv hb]
  refine ⟨A,ho,hc,hm,hs,σ,hσ,sec,h0,fun w ↦ ?_⟩
  have : PreconnectedSpace ↥A := Subtype.preconnectedSpace hc.isPreconnected
  refine (D.readFrame_eq Δ continuous_subtype_val (fun x : A ↦ hs x.property) hσ sec w ⟨z,hm⟩).trans ?_
  congr 2

end Descent

section Overlaps
variable (b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V) {K' : P.Shrink} (E : F.Sheet K')
    {w : K'.patch.O.ratPt}

theorem mem_up (hz : z ∈ D.c.target) : F.B.obj (D.up z) ∈ F.A D.i := by
  rw [D.obj]
  exact D.mem hz

/-- Transition between two independently refined windows, over a common
point of the original quotient.  It lives on the actual normed flag spaces. -/
def transition (hz : z ∈ D.c.target) (hw : w ∈ E.c.target) (e : K.j.pt z = K'.j.pt w) :=
  PureFrameTate.overlap F.C b F.B D.i E.i
    ⟨(D.up z,E.up w),(D.base hz).trans (e.trans (E.base hw).symm)⟩

theorem transition_self (hz : z ∈ D.c.target) :
    D.transition b D hz hz rfl = LinearEquiv.refl ℂ _ :=
  PureFrameTate.overlap_unit F.C b F.B F.op F.respect D.i (D.up z) (D.mem_up hz)

theorem transition_comp {K'' : P.Shrink} (C : F.Sheet K'') {u : K''.patch.O.ratPt}
    (hz : z ∈ D.c.target) (hw : w ∈ E.c.target) (hu : u ∈ C.c.target)
    (e : K.j.pt z = K'.j.pt w) (e' : K'.j.pt w = K''.j.pt u) :
    (D.transition b E hz hw e).trans (E.transition b C hw hu e') =
      D.transition b C hz hu (e.trans e') :=
  PureFrameTate.overlap_comp F.C b F.B F.op F.respect D.i E.i C.i (D.up z) (E.up w) (C.up u)
    ((D.base hz).trans (e.trans (E.base hw).symm)) ((E.base hw).trans (e'.trans (C.base hu).symm))
    (D.mem_up hz) (E.mem_up hw) (C.mem_up hu)

/-- Local constancy on every continuous family in the fibre product of
analytic sheets. The two principal open immersions may be different. -/
theorem transition_locallyConstant {X : Type} [TopologicalSpace X]
    {a : X → K.patch.O.ratPt} {a' : X → K'.patch.O.ratPt}
    (ha : Continuous a) (ha' : Continuous a') (hd : ∀ x, a x ∈ D.c.target)
    (he : ∀ x, a' x ∈ E.c.target) (eq : ∀ x, K.j.pt (a x) = K'.j.pt (a' x)) :
    IsLocallyConstant (fun x ↦ D.transition b E (hd x) (he x) (eq x)) := by
  let p : X → PureFrameTate.Double F.B := fun x ↦ ⟨(D.up (a x),E.up (a' x)),
    (D.base (hd x)).trans ((eq x).trans (E.base (he x)).symm)⟩
  have hd' : Continuous (fun x ↦ D.up (a x)) := continuous_iff_continuousAt.mpr fun x ↦
    (K.u.continuous_pt _).continuousAt.comp ((D.c.symm_regAt (hd x)).continuousAt.comp ha.continuousAt)
  have he' : Continuous (fun x ↦ E.up (a' x)) := continuous_iff_continuousAt.mpr fun x ↦
    (K'.u.continuous_pt _).continuousAt.comp ((E.c.symm_regAt (he x)).continuousAt.comp ha'.continuousAt)
  have hp : Continuous p := (hd'.prodMk he').subtype_mk _
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  exact (hp.continuousAt (x := x)).eventually (PureFrameTate.overlap_germ F.C b F.B F.op
    F.respect D.i E.i (p x) (D.mem_up (hd x)) (E.mem_up (he x)))

/-- Any representative of the same descended frame computes exactly this
transition, even if the two algebraic opens were shrunk independently. -/
theorem transition_frame {Y : Type} [TopologicalSpace Y] {p : Y → P.O.ratPt}
    (Δ : F.B.Comparison F.C.Z.proj F.C.act p) (hz : z ∈ D.c.target) (hw : w ∈ E.c.target)
    {y : Y} (hy : p y = K.j.pt z) (hy' : p y = K'.j.pt w) :
    D.transition b E hz hw (hy.symm.trans hy') =
      (PureFrameTate.identify D.i F.C b (D.frame Δ z hz y hy)).trans
        (PureFrameTate.identify E.i F.C b (E.frame Δ w hw y hy')).symm := by
  have h₁ := hy.trans (D.base hz).symm
  have h₂ := hy'.trans (E.base hw).symm
  obtain ⟨r,hs,ht⟩ := F.B.overlap (D.up z) (E.up w) (h₁.symm.trans h₂)
  have hr : F.C.act r (D.frame Δ z hz y hy) = E.frame Δ w hw y hy' :=
    Δ.arrow _ _ r hs ht y h₁ h₂
  unfold transition
  rw [PureFrameTate.overlap_eq F.C b F.B F.op F.respect D.i E.i _ (D.mem_up hz) (E.mem_up hw)
    r hs ht, PureFrameTate.transition_at F.C b D.i E.i r (hs.symm ▸ D.mem_up hz)
    (ht.symm ▸ E.mem_up hw) (D.frame Δ z hz y hy) (hs.trans ((D.obj z).trans
      (D.frame_proj Δ hz hy).symm)), hr]

variable {b}
/-- The effective variation on these sheets glues by the same locally
constant isometry on the filtration, the grading and the polarization. -/
theorem transition_preserves (h : PureFrameGrading.Compatible b G F.A F.q)
    (hz : z ∈ D.c.target) (hw : w ∈ E.c.target) (e : K.j.pt z = K'.j.pt w) :
    let a := D.transition b E hz hw e
    (∀ d v, a v ∈ (E.flags h w).fil d ↔ v ∈ (D.flags h z).fil d) ∧
    (∀ d v, a v ∈ (E.flags h w).grade d ↔ v ∈ (D.flags h z).grade d) ∧
    (∀ v u, (PureFrameTate.modelAt h E.i ⟨E.i,F.mem _⟩).h (a v) (a u) =
      (PureFrameTate.modelAt h D.i ⟨D.i,F.mem _⟩).h v u) := by
  have H := PureFrameTate.overlap_preserves F.C h F.B D.i E.i ⟨D.i,F.mem _⟩ ⟨E.i,F.mem _⟩
    ⟨(D.up z,E.up w),(D.base hz).trans (e.trans (E.base hw).symm)⟩ (D.mem_up hz) (E.mem_up hw)
  dsimp only at H
  rw [D.obj,E.obj] at H
  exact H

end Overlaps

end Sheet

/-- Retain any specified point on the refined cover when choosing a sheet. -/
theorem sheet_through (x : K.patch.T.ratPt) :
    ∃ D : F.Sheet K, x ∈ D.c.source ∧ D.i = K.patch.v.pt x := by
  let i := K.patch.v.pt x
  obtain ⟨c,hx,he,hs⟩ := (K.patch.g.holIsoAt_pt x).exists_chart_subset
    (((F.opened i).preimage (K.patch.v.continuous_pt _)).mem_nhds
      (show K.patch.v.pt x ∈ F.A i from F.mem i))
  exact ⟨⟨i,c,he,hs⟩,hx,rfl⟩

/-- In every nonempty analytic open of the refined quotient one may take a
connected sheet on which the original lift and the quotient representative
are both immersive at *every* point, with a bijective change of tangent space. -/
theorem exists_immersive_sheet {A : Set K.patch.O.ratPt} (ha : IsOpen A) (hne : A.Nonempty) :
    ∃ D : F.Sheet K, D.c.target ⊆ A ∧ IsConnected D.c.target ∧
      ∀ z ∈ D.c.target, Function.Bijective (dHol D.atlas z) ∧
        Function.Injective (dHol (F.q D.i) (D.atlas z)) ∧ Function.Injective (dHol D.period z) := by
  have := ret_ratPt_locallyPathConnected K.patch.O
  obtain ⟨y,hy⟩ := hne
  obtain ⟨x,hx⟩ := K.patch.g.ac_surjective y
  obtain ⟨D,hs,-⟩ := F.sheet_through K x
  have ht : y ∈ D.c.target := by rw [← hx, ← D.etale]; exact D.c.map_source hs
  obtain ⟨ho,hd⟩ := D.good_open_dense
  let U := A ∩ {z | z ∈ D.c.target ∧ Function.Injective (dHol D.period z)}
  obtain ⟨z,hz⟩ := mem_closure_iff.mp (hd ht) A ha hy
  let B := connectedComponentIn U z
  have hb : B ⊆ U := connectedComponentIn_subset _ _
  have ob : IsOpen B := (ha.inter ho).connectedComponentIn
  have tb : B ⊆ D.c.target := fun _ h ↦ (hb h).2.1
  refine ⟨D.restrict B, ?_⟩
  rw [D.restrict_target ob tb]
  refine ⟨fun _ h ↦ (hb h).1, isConnected_connectedComponentIn_iff.mpr hz, fun w hw ↦ ?_⟩
  have hi := (hb hw).2.2
  exact ⟨D.bijective_dHol_atlas (tb hw), (D.injective_iff (tb hw)).mp hi, hi⟩

attribute [local instance] Restriction.top

namespace Restriction
variable {F} (r : F.Restriction)

/-- A representative in the original frame space. Only invariant functions
of this representative will be used. -/
def representative (y : r.V) : F.C.Z.TotalSpace :=
  (r.comparison.fiber (F.B.onto (r.v y)).choose
    ⟨y,(F.B.onto (r.v y)).choose_spec.symm⟩).val

/-- The same function on the original descent works for every refinement.
It can be evaluated over *any* point of the finite étale chart. -/
theorem invariant {E : Type} (φ : F.C.Z.TotalSpace → E)
    (hφ : ∀ a b, J.source a = F.C.Z.proj b → φ (F.C.act a b) = φ b)
    (x : P.T.ratPt) (y : r.V) (hy : r.v y = F.B.base x) :
    φ (r.representative y) = φ (r.comparison.fiber x ⟨y,hy⟩).val := by
  let w := (F.B.onto (r.v y)).choose
  have hw : F.B.base w = r.v y := (F.B.onto (r.v y)).choose_spec
  obtain ⟨a,hs,ht⟩ := F.B.overlap x w (hy.symm.trans hw.symm)
  have e := r.comparison.arrow _ _ a hs ht y hy hw.symm
  have hp : F.C.Z.proj (r.comparison.fiber x ⟨y,hy⟩).val = F.B.obj x :=
    (r.comparison.fiber x ⟨y,hy⟩).property
  exact (congrArg φ e.symm).trans (hφ _ _ (hs.trans hp.symm))

variable {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)

/-- Grading in the fixed reference space, on the original descent. -/
def grading (y : r.V) := h.frameGrading F.C (r.representative y)

def pairing (b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V) (y : r.V) := PureFrameGrading.form b F.C (r.representative y)

theorem polarized (y : r.V) : Polarizes (r.pairing b y) (r.grading h y) :=
  h.polarizes F.C (r.representative y)

/-- In particular the grading and its polarization on this one descent
are computed by the actual selected lift over every smaller window. -/
theorem at_sheet {K : P.Shrink} (D : F.Sheet K) {z : K.patch.O.ratPt} (hz : z ∈ D.c.target)
    {y : r.V} (hy : r.v y = K.j.pt z) :
    r.grading h y = h.frameGrading F.C (D.frame r.comparison z hz y hy) ∧
    r.pairing b y = PureFrameGrading.form b F.C (D.frame r.comparison z hz y hy) := by
  have e := hy.trans (D.base hz).symm
  exact ⟨r.invariant (h.frameGrading F.C) (fun a w ha ↦ (h.arrow F.C a w ha).1) (D.up z) y e,
    r.invariant (PureFrameGrading.form b F.C) (fun a w ha ↦ (h.arrow F.C a w ha).2) (D.up z) y e⟩

end Restriction

/-- A connected immersive sheet equipped with a continuous section of the
chosen original descent.  This uses the actual covering in `Restriction`. -/
structure FlatSheet (r : F.Restriction) where
  D : F.Sheet K
  connected : IsConnected D.c.target
  inj : ∀ z ∈ D.c.target, Function.Injective (dHol D.period z)
  σ : ↥D.c.target → r.V
  cont : Continuous σ
  sec : ∀ z : D.c.target, r.v (σ z) = K.j.pt z.val

/-- One can choose a flat sheet inside any nonempty analytic open, for any
restriction of the original frame system to the original quotient. -/
theorem exists_flat_sheet (r : F.Restriction) {A : Set K.patch.O.ratPt}
    (ha : IsOpen A) (hne : A.Nonempty) :
    ∃ T : F.FlatSheet K r, T.D.c.target ⊆ A := by
  obtain ⟨D,hs,hc,hi⟩ := F.exists_immersive_sheet K ha hne
  obtain ⟨z,hz⟩ := hc.nonempty
  obtain ⟨b,hb⟩ := F.C.surj (F.B.obj (D.up z))
  let y := (r.comparison.fiber (D.up z)).symm ⟨b,hb⟩
  have hy : r.v y.val = K.j.pt z := Eq.trans y.property (D.base hz)
  obtain ⟨B,ho,conn,_,sub,σ,hσ,sec,-⟩ := D.exists_flat_lift r.comparison r.hv hz hy
  have e := D.restrict_target ho sub
  have incl : (D.restrict B).c.target ⊆ B := e.subset
  let a : ↥(D.restrict B).c.target → B := fun w ↦ ⟨w.val,incl w.property⟩
  have ca : Continuous a := continuous_subtype_val.subtype_mk _
  refine ⟨⟨D.restrict B, e.symm ▸ conn, fun w hw ↦ (hi w (sub (incl hw))).2.2,
    σ ∘ a,hσ.comp ca,fun w ↦ sec (a w)⟩,incl.trans (sub.trans hs)⟩

namespace FlatSheet
variable {F K} {r : F.Restriction} (T : F.FlatSheet K r)

/-- The actual local lift to the original frame bundle. -/
def Z (z : T.D.c.target) : F.C.Z.TotalSpace :=
  T.D.frame r.comparison z.val z.property (T.σ z) (T.sec z)

theorem continuous_Z : Continuous T.Z :=
  T.D.continuous_frame r.comparison continuous_subtype_val (fun z ↦ z.property) T.cont T.sec

theorem proj_Z (z : T.D.c.target) : F.C.Z.proj (T.Z z) = T.D.atlas z.val :=
  T.D.frame_proj r.comparison z.property (T.sec z)

theorem constant (u v : T.D.c.target) :
    Charts.readFrame F.C.F F.C.Z T.D.i (T.Z u) = Charts.readFrame F.C.F F.C.Z T.D.i (T.Z v) := by
  have : PreconnectedSpace ↥T.D.c.target := Subtype.preconnectedSpace T.connected.isPreconnected
  exact T.D.readFrame_eq r.comparison continuous_subtype_val (fun z ↦ z.property) T.cont T.sec u v

theorem inj_chart {z : K.patch.O.ratPt} (hz : z ∈ T.D.c.target) :
    Function.Injective (dHol (F.q T.D.i) (T.D.atlas z)) :=
  (T.D.injective_iff hz).mp (T.inj z hz)

variable {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)

/-- One fixed linear coordinate at `o` computes all steps of the descended
filtration on the whole connected sheet, using just the original period lift. -/
theorem mem_step (o z : T.D.c.target) (k : ℤ)
    (w : ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀) :
    w ∈ (r.grading h (T.σ z)).step k ↔ ∀ p v, v ∈ (T.D.period z.val).fil p →
      (PureFrameGrading.coord b F.C T.D.i (T.Z o) w).val v ∈ (T.D.period z.val).fil (p+k) := by
  have hz : F.C.Z.proj (T.Z z) ∈ F.A T.D.i := by rw [T.proj_Z]; exact T.D.mem z.property
  have he : r.grading h (T.σ z) = h.frameGrading F.C (T.Z z) :=
    (r.at_sheet h T.D z.property (T.sec z)).1
  rw [he,h.mem_step F.C T.D.i (T.Z z) hz, T.proj_Z]
  unfold PureFrameGrading.coord
  rw [T.constant z o]
  rfl

include h in
theorem pairing_eq (o z : T.D.c.target) : r.pairing b (T.σ z) = r.pairing b (T.σ o) := by
  have he (w : T.D.c.target) : r.pairing b (T.σ w) =
      PureFrameGrading.formAt b F.C T.D.i (T.Z w) := by
    have hw : F.C.Z.proj (T.Z w) ∈ F.A T.D.i := by rw [T.proj_Z]; exact T.D.mem w.property
    exact (r.at_sheet h T.D w.property (T.sec w)).2.trans (h.in_chart F.C _ _ hw).2
  rw [he,he]
  unfold PureFrameGrading.formAt PureFrameGrading.coord
  rw [T.constant z o]

/-- The lift obtained from the descended covering coincides with the
parallel sheet in the actual atlas trivialization based at any `o`. -/
theorem sheet_eq (o z : T.D.c.target) :
    PureFrameTate.sheet T.D.i F.C (T.Z o) (T.D.atlas z.val) = T.Z z := by
  have he : (F.C.Z.localTriv T.D.i (T.Z o)).2 = (F.C.Z.localTriv T.D.i (T.Z z)).2 := by
    apply LinearEquiv.ext
    intro v
    apply (Charts.frame F.C.F T.D.i).injective
    exact DFunLike.congr_fun (T.constant o z) v
  have hm : F.C.Z.proj (T.Z z) ∈ F.A T.D.i := by rw [T.proj_Z]; exact T.D.mem z.property
  refine Eq.trans ?_ (PureFrameTate.sheet_self T.D.i F.C (T.Z z) hm)
  unfold PureFrameTate.sheet
  rw [he,T.proj_Z]

/-- A single, fixed complex linear isomorphism reads both the effective
filtration and the signed pairing of the descended frame on the entire open. -/
theorem effective_at (o z : T.D.c.target) :
    let a := PureFrameTate.identify T.D.i F.C b (T.Z o)
    let y := r.representative (T.σ z)
    (∀ p, (T.D.flags h z.val).fil p =
      ((PureFrameTate.effective F.C h y).step p).comap a.toLinearMap) ∧
    (∀ v w, (PureFrameTate.modelAt h T.D.i ⟨T.D.i,F.mem _⟩).h v w =
      PureFrameTate.pairing F.C b y (a v) (a w)) := by
  have H := PureFrameTate.on_sheet h T.D.i ⟨T.D.i,F.mem _⟩ F.C (T.Z o) (T.D.mem z.property)
  dsimp only at H ⊢
  rw [T.sheet_eq o z] at H
  have eg : h.frameGrading F.C (r.representative (T.σ z)) = h.frameGrading F.C (T.Z z) :=
    (r.at_sheet h T.D z.property (T.sec z)).1
  have ep : PureFrameGrading.form b F.C (r.representative (T.σ z)) =
      PureFrameGrading.form b F.C (T.Z z) := (r.at_sheet h T.D z.property (T.sec z)).2
  unfold PureFrameTate.effective PureFrameTate.pairing
  rw [eg,ep]
  exact H

/-- Both the original and the effective maps are immersive at the same
quotient point, with the actual atlas tangent as the comparison. -/
theorem exists_immersive :
    ∃ z ∈ T.D.c.target, Function.Bijective (dHol T.D.atlas z) ∧
      HolImmersionAt T.D.period z ∧ HolImmersionAt (T.D.flags h) z ∧
      Function.Injective (ImmersedPolarized.differential (T.D.flags h) z) := by
  obtain ⟨z,hz⟩ := T.connected.nonempty
  obtain ⟨w,hw,_,hi⟩ := mem_closure_iff.mp ((T.D.graded_open_dense h).2 hz) _ T.D.c.open_target hz
  exact ⟨w,hw,T.D.bijective_dHol_atlas hw,
    HolImmersionAt.of_injective_dHol_of_hasDim (K.patch.O.π.hasDim_an w) (T.D.hol hw) (T.inj w hw),
    T.D.flags_immersion h hw hi,hi⟩

/-- On a smaller connected analytic open the section is literally the
restriction of the same lift to the original descent. -/
def restrict {A : Set K.patch.O.ratPt} (ha : IsOpen A) (hc : IsConnected A)
    (hs : A ⊆ T.D.c.target) : F.FlatSheet K r := by
  have he := T.D.restrict_target ha hs
  have sub : (T.D.restrict A).c.target ⊆ T.D.c.target := he.subset.trans hs
  let a : ↥(T.D.restrict A).c.target → T.D.c.target := fun z ↦ ⟨z.val,sub z.property⟩
  have ca : Continuous a := continuous_subtype_val.subtype_mk _
  exact ⟨T.D.restrict A, he.symm ▸ hc, fun z hz ↦ T.inj z (sub hz), T.σ ∘ a,
    T.cont.comp ca,fun z ↦ T.sec (a z)⟩

/-- Keep any given point of maximal graded rank and the original section
while imposing both immersion conditions everywhere on a connected open. -/
theorem regular_through {z : K.patch.O.ratPt} (hz : z ∈ T.D.c.target)
    (hi : Function.Injective (ImmersedPolarized.differential (T.D.flags h) z)) :
    ∃ (E : F.FlatSheet K r) (sub : E.D.c.target ⊆ T.D.c.target),
      z ∈ E.D.c.target ∧ (∀ w : E.D.c.target, E.σ w = T.σ ⟨w.val,sub w.property⟩) ∧
      ∀ w ∈ E.D.c.target, HolImmersionAt E.D.period w ∧ HolImmersionAt (E.D.flags h) w ∧
        Function.Injective (ImmersedPolarized.differential (E.D.flags h) w) := by
  have := ret_ratPt_locallyPathConnected K.patch.O
  let A := {w | w ∈ T.D.c.target ∧ Function.Injective (ImmersedPolarized.differential (T.D.flags h) w)}
  let B := connectedComponentIn A z
  have hs : B ⊆ A := connectedComponentIn_subset _ _
  have ht : B ⊆ T.D.c.target := fun _ hw ↦ (hs hw).1
  have ho : IsOpen B := (T.D.graded_open_dense h).1.connectedComponentIn
  have hc : IsConnected B := isConnected_connectedComponentIn_iff.mpr ⟨hz,hi⟩
  let E := T.restrict ho hc ht
  have he : E.D.c.target = B := T.D.restrict_target ho ht
  refine ⟨E,he.subset.trans ht,he.symm.subset (mem_connectedComponentIn ⟨hz,hi⟩),fun _ ↦ rfl,?_⟩
  intro w hw
  have hg := hs (he.subset hw)
  exact ⟨HolImmersionAt.of_injective_dHol_of_hasDim (K.patch.O.π.hasDim_an w) (E.D.hol hw)
    (E.inj w hw), T.D.flags_immersion h hg.1 hg.2,hg.2⟩

end FlatSheet

end SelectedFrame

/-- The same analytic sheet is immersive into the original ambient fibre,
including when the latter is singular. -/
theorem ImmersedPatch.sheet_immersion (I : ImmersedPatch J₀)
    {F : SelectedFrame G H L I.f I.patch} {K : I.patch.Shrink} (D : F.Sheet K)
    {z : K.patch.O.ratPt} (hz : z ∈ D.c.target) : HolImmersionAt (I.f.pt ∘ D.atlas) z := by
  have h : HolImmersionAt (K.patch.v ≫ I.f).pt (D.c.symm z) :=
    (I.shrink K).holEmbedding.holImmersion _
  rw [show (K.patch.v ≫ I.f).pt = I.f.pt ∘ K.patch.v.pt from funext fun x ↦ SFT.pt_comp _ _ _] at h
  exact h.comp (D.c.symm.holIsoAt hz).holImmersionAt

open ImmersedPolarized in
/-- For the selected lift, the actual graded differential after shrinking
is the ambient one along the inverse étale tangent, with no germ equality
left to be supplied by the caller. -/
theorem ImmersedPatch.sheet_differential (I : ImmersedPatch J₀)
    {F : SelectedFrame G H L I.f I.patch} {K : I.patch.Shrink} (D : F.Sheet K)
    {x : K.patch.T.ratPt} (hx : x ∈ D.c.source) :
    differential D.period (K.patch.g.pt x) =
      (differential (L (I.f.pt D.i)).extend ((K.patch.v ≫ I.f).pt x)).comp
        ((I.shrink K).tangentLift x) := by
  have hm : (K.patch.v ≫ I.f).pt x ∈ (L (I.f.pt D.i)).dom := by
    rw [SFT.pt_comp]
    exact F.sub D.i (D.sub hx)
  have ht : K.patch.g.pt x ∈ D.c.target := by rw [← D.etale]; exact D.c.map_source hx
  refine (I.shrink K).differential_of_sheet (L (I.f.pt D.i)) x hm (D.hol ht) ?_
  filter_upwards [D.c.open_source.mem_nhds hx] with y hy
  change F.q D.i (K.patch.v.pt (D.c.symm (K.patch.g.pt y))) =
    (L (I.f.pt D.i)).extend ((K.patch.v ≫ I.f).pt y)
  rw [← D.etale, D.c.left_inv hy, F.eq, SFT.pt_comp]
  rfl

attribute [local instance] SelectedFrame.Restriction.top

/-- Starting from the original local lifts, first choose the system and its
actual descent, then refine inside prescribed algebraic opens and take a flat
immersive sheet.  No rank, comparison or local section is assumed. -/
theorem ImmersedPatch.exists_flat_shrink (I : ImmersedPatch J₀) (orb : J₀.GermOrbits G L)
    (hol : ∀ (g : G) (z : Flag M), HolAt (fun y : Flag M ↦ g • y) z)
    (horizontal : ∀ x, (L x).BranchHorizontal)
    (B : I.patch.O.X.Opens) (hb : (B : Set I.patch.O.X).Nonempty)
    (U : I.R.U.Opens) (hd : Dense (U : Set I.R.U)) :
    ∃ (F : SelectedFrame G H L I.f I.patch) (r : F.Restriction) (K : I.patch.Shrink),
      range K.j.hom ⊆ (B : Set I.patch.O.X) ∧ range K.patch.v.hom ⊆ (U : Set I.R.U) ∧
      (∃ b : Γ(I.patch.O.X, ⊤), range K.j.hom = (I.patch.O.X.basicOpen b : Set I.patch.O.X)) ∧
      Nonempty (F.FlatSheet K r) := by
  obtain ⟨F⟩ := I.frames (H := H) orb hol horizontal
  obtain ⟨r⟩ := F.has_restriction
  obtain ⟨K,hB,hU,hb'⟩ := I.patch.exists_shrink_in B hb U hd
  have := ret_ratPt_connected K.patch.O
  obtain ⟨T,-⟩ := F.exists_flat_sheet K r isOpen_univ Set.univ_nonempty
  exact ⟨F,r,K,hB,hU,hb',⟨T⟩⟩

section Input
open PeriodDomainInput FlagIsometry
attribute [local instance] PolarizedCover.addW PolarizedCover.modW PolarizedCover.normV
  PolarizedCover.modV PolarizedCover.finV PolarizedCover.count PolarizedCover.flagAction
universe u
variable {W : Type} [AddCommGroup W] [Module ℝ W] {A : Data W}
    {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)}
    {hΓ : Γ ≤ realIsometries A.Q} [Countable Γ]

/-- For actual period-domain lifts, a principal subwindow, a flat local section
of the original descent and a connected open of common immersion.  Equivariance,
polarization and rank assertions require no additional input. -/
theorem ImmersedPatch.exists_variation_shrink (I : ImmersedPatch J₀)
    (ℒ : A.Lifts.{u} β Γ hΓ J₀.reduced)
    (B : I.patch.O.X.Opens) (hb : (B : Set I.patch.O.X).Nonempty)
    (U : I.R.U.Opens) (hd : Dense (U : Set I.R.U)) :
    letI := finiteDimensional_real β
    letI := A.flagAction β Γ hΓ
    ∃ (F : SelectedFrame Γ W (PureFrameTate.actual ℒ) I.f I.patch)
      (r : F.Restriction) (K : I.patch.Shrink) (T : F.FlatSheet K r),
      range K.j.hom ⊆ (B : Set I.patch.O.X) ∧ range K.patch.v.hom ⊆ (U : Set I.R.U) ∧
      (∃ b : Γ(I.patch.O.X, ⊤), range K.j.hom = (I.patch.O.X.basicOpen b : Set I.patch.O.X)) ∧
      let h := PureFrameTate.selected_compatible ℒ F
      ∀ z ∈ T.D.c.target, Function.Bijective (dHol T.D.atlas z) ∧
        HolImmersionAt (I.f.pt ∘ T.D.atlas) z ∧ HolImmersionAt T.D.period z ∧
        HolImmersionAt (T.D.flags h) z ∧
        Function.Injective (ImmersedPolarized.differential (T.D.flags h) z) := by
  let := finiteDimensional_real β
  let := A.flagAction β Γ hΓ
  let C := ℒ.toPolarizedCover (J := J₀)
  obtain ⟨F,r,K,hB,hU,hbasic,⟨T⟩⟩ := I.exists_flat_shrink (H := W)
    (G := Γ) (L := PureFrameTate.actual ℒ) (J₀.germOrbits_liftReduced C.orbits)
    (holAt_subgroupAction C.b C.Q C.c C.form C.Γ C.pres)
    (J₀.branchHorizontal_liftReduced C.horizontal) B hb U hd
  let h := PureFrameTate.selected_compatible ℒ F
  obtain ⟨z,hz,-,-,-,hg⟩ := T.exists_immersive h
  obtain ⟨E,_,_,_,hi⟩ := T.regular_through h hz hg
  exact ⟨F,r,K,E,hB,hU,hbasic,fun w hw ↦ ⟨E.D.bijective_dHol_atlas hw,
    I.sheet_immersion E.D hw,hi w hw⟩⟩

end Input
end Positive.Active
end

#print axioms Positive.Active.ImmersedPatch.shrink
#print axioms Positive.Active.SelectedFrame.shrink
#print axioms Positive.Active.SelectedFrame.shrink_cover
#print axioms Positive.Active.SelectedFrame.shrink_period
#print axioms Positive.Active.SelectedFrame.Sheet
#print axioms Positive.Active.SelectedFrame.Sheet.up
#print axioms Positive.Active.SelectedFrame.Sheet.atlas
#print axioms Positive.Active.SelectedFrame.Sheet.period
#print axioms Positive.Active.SelectedFrame.Sheet.obj
#print axioms Positive.Active.SelectedFrame.Sheet.base
#print axioms Positive.Active.SelectedFrame.Sheet.mem
#print axioms Positive.Active.SelectedFrame.Sheet.lift
#print axioms Positive.Active.SelectedFrame.Sheet.holIsoAt_atlas
#print axioms Positive.Active.SelectedFrame.Sheet.bijective_dHol_atlas
#print axioms Positive.Active.SelectedFrame.Sheet.hol_q
#print axioms Positive.Active.SelectedFrame.Sheet.hol
#print axioms Positive.Active.SelectedFrame.Sheet.derivative
#print axioms Positive.Active.SelectedFrame.Sheet.injective_iff
#print axioms Positive.Active.SelectedFrame.Sheet.horizontal
#print axioms Positive.Active.SelectedFrame.Sheet.immersion
#print axioms Positive.Active.SelectedFrame.Sheet.good_open_dense
#print axioms Positive.Active.SelectedFrame.Sheet.restrict
#print axioms Positive.Active.SelectedFrame.Sheet.restrict_target
#print axioms Positive.Active.SelectedFrame.Sheet.atlasChart
#print axioms Positive.Active.SelectedFrame.Sheet.atlasChart_target
#print axioms Positive.Active.SelectedFrame.Sheet.atlasChart_symm
#print axioms Positive.Active.SelectedFrame.Sheet.flags
#print axioms Positive.Active.SelectedFrame.Sheet.variation
#print axioms Positive.Active.SelectedFrame.Sheet.hol_flags
#print axioms Positive.Active.SelectedFrame.Sheet.graded_kernel
#print axioms Positive.Active.SelectedFrame.Sheet.graded_open_dense
#print axioms Positive.Active.SelectedFrame.Sheet.flags_immersion
#print axioms Positive.Active.SelectedFrame.Sheet.frame
#print axioms Positive.Active.SelectedFrame.Sheet.frame_proj
#print axioms Positive.Active.SelectedFrame.Sheet.frame_arrow
#print axioms Positive.Active.SelectedFrame.Sheet.change
#print axioms Positive.Active.SelectedFrame.Sheet.continuous_frame
#print axioms Positive.Active.SelectedFrame.Sheet.readFrame_eq
#print axioms Positive.Active.SelectedFrame.Sheet.exists_flat_lift
#print axioms Positive.Active.SelectedFrame.Sheet.mem_up
#print axioms Positive.Active.SelectedFrame.Sheet.transition
#print axioms Positive.Active.SelectedFrame.Sheet.transition_self
#print axioms Positive.Active.SelectedFrame.Sheet.transition_comp
#print axioms Positive.Active.SelectedFrame.Sheet.transition_locallyConstant
#print axioms Positive.Active.SelectedFrame.Sheet.transition_frame
#print axioms Positive.Active.SelectedFrame.Sheet.transition_preserves
#print axioms Positive.Active.SelectedFrame.sheet_through
#print axioms Positive.Active.SelectedFrame.exists_immersive_sheet
#print axioms Positive.Active.SelectedFrame.Restriction.representative
#print axioms Positive.Active.SelectedFrame.Restriction.invariant
#print axioms Positive.Active.SelectedFrame.Restriction.grading
#print axioms Positive.Active.SelectedFrame.Restriction.pairing
#print axioms Positive.Active.SelectedFrame.Restriction.polarized
#print axioms Positive.Active.SelectedFrame.Restriction.at_sheet
#print axioms Positive.Active.SelectedFrame.FlatSheet
#print axioms Positive.Active.SelectedFrame.exists_flat_sheet
#print axioms Positive.Active.SelectedFrame.FlatSheet.Z
#print axioms Positive.Active.SelectedFrame.FlatSheet.continuous_Z
#print axioms Positive.Active.SelectedFrame.FlatSheet.proj_Z
#print axioms Positive.Active.SelectedFrame.FlatSheet.constant
#print axioms Positive.Active.SelectedFrame.FlatSheet.inj_chart
#print axioms Positive.Active.SelectedFrame.FlatSheet.mem_step
#print axioms Positive.Active.SelectedFrame.FlatSheet.pairing_eq
#print axioms Positive.Active.SelectedFrame.FlatSheet.sheet_eq
#print axioms Positive.Active.SelectedFrame.FlatSheet.effective_at
#print axioms Positive.Active.SelectedFrame.FlatSheet.exists_immersive
#print axioms Positive.Active.SelectedFrame.FlatSheet.restrict
#print axioms Positive.Active.SelectedFrame.FlatSheet.regular_through
#print axioms Positive.Active.ImmersedPatch.sheet_immersion
#print axioms Positive.Active.ImmersedPatch.sheet_differential
#print axioms Positive.Active.ImmersedPatch.exists_flat_shrink
#print axioms Positive.Active.ImmersedPatch.exists_variation_shrink
