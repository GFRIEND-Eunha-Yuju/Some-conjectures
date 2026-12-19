import DengLogChange
import DengGraphHorizontal
import DengSchwarzNear
import DengGradeNorm
import DengFilteredCoframe

/-! # Logarithmic Schwarz bounds on the actual resolved graph atlas

We continue *markings*, not values of the period map, over a convex log box.
The germ covering is built from the flat changes of the resolved atlas. This
allows different graph neighbourhoods at every point and does not remove
any additional components of the original sheet. Only one fibre is involved.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
open scoped TensorProduct

namespace Positive.Active
open Resolved PathGeneration TransportAdapter HodgeAdapter Higgs.Plucker PureFrameTate ImmersedPolarized
open Deng Deng.GradeDet Deng.TensorBlocks Deng.GriffithsPower Deng.TensorGrading
open PolyDisc
namespace SelectedFrame.Restriction.ResolvedPluckerChart

open Q478.Res.LiftGerm in
/-- Trivialize a locally constant cocycle over a simply connected space.
`U` need not vary continuously. The formula in *each* chart is a germ formula. -/
private theorem flatGauge {X ι E : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [AddCommGroup E] [Module ℂ E]
    (W : ι → Set X) (ho : ∀ i, IsOpen (W i)) (U : X → ι) (hu : ∀ x, x ∈ W (U x))
    (T : ∀ i j x, x ∈ W i → x ∈ W j → E ≃ₗ[ℂ] E)
    (hc : ∀ i j k x hi hj hk, (T i j x hi hj).trans (T j k x hj hk) = T i k x hi hk)
    (hl : ∀ i j x hi hj, ∀ᶠ y in 𝓝 x, ∀ ui uj, T i j y ui uj = T i j x hi hj) (x₀ : X) :
    ∃ g : X → E ≃ₗ[ℂ] E, g x₀ = LinearEquiv.refl ℂ E ∧
      ∀ i x, x ∈ W i → ∃ a : E ≃ₗ[ℂ] E, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ W i,
        g y = (T (U y) i y (hu y) hy).trans a := by
  classical
  let B (i : ι) (a : E ≃ₗ[ℂ] E) (y : X) :=
    if h : y ∈ W i then (T (U y) i y (hu y) h).trans a else a
  have transfer (i j : ι) (a : E ≃ₗ[ℂ] E) (x : X) (hi : x ∈ W i) (hj : x ∈ W j) :
      ∃ c, B i a =ᶠ[𝓝 x] B j c := by
    refine ⟨(T j i x hj hi).trans a, ?_⟩
    filter_upwards [(ho i).eventually_mem hi, (ho j).eventually_mem hj,
      hl j i x hj hi] with y ui uj he
    simp only [B, dite_eq_left ui, dite_eq_left uj, ← he uj ui]
    exact congrArg (fun e ↦ e.trans a) (hc (U y) j i y (hu y) uj ui).symm
  have cov : IsCoveringMap (Point.base : Point W B → X) := by
    refine Q478.Res.LiftGerm.covering ho (fun x ↦ ⟨U x,hu x⟩) transfer ?_
    intro i a c y hy he
    have h := he.self_of_nhds
    simp only [B,dite_eq_left hy] at h
    have : a = c := by
      ext v
      obtain ⟨w,rfl⟩ := (T (U y) i y (hu y) hy).surjective v
      exact DFunLike.congr_fun h w
    subst c; exact Set.eqOn_refl _ _
  let a₀ := (T (U x₀) (U x₀) x₀ (hu x₀) (hu x₀)).symm
  let d := sectionAt W B (U x₀) a₀ ⟨x₀,hu x₀⟩
  obtain ⟨t,⟨h₀,ht⟩,_⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ d rfl
  have base (x) : (t x).base = x := congrFun ht x
  let g (x) := (t x).germ.value
  refine ⟨g, ?_, ?_⟩
  · unfold g; rw [h₀]
    change B (U x₀) a₀ x₀ = _
    simp only [B,dite_eq_left (hu x₀),a₀,LinearEquiv.self_trans_symm]
  · intro i x hi
    obtain ⟨j,c,hj,hg⟩ := (t x).represented
    have hs : t x ∈ Q478.Res.LiftGerm.sheet W B j c := ⟨hj,hg⟩
    have rep : g =ᶠ[𝓝 x] B j c := by
      filter_upwards [t.continuous.continuousAt.eventually
        ((sheet_open j c (ho j)).eventually_mem hs)] with y hy
      exact (congrArg Germ.value hy.2).trans (congrArg (B j c) (base y))
    obtain ⟨a,ha⟩ := transfer j i c x (base x ▸ hj) hi
    refine ⟨a,?_⟩
    filter_upwards [rep.trans ha] with y he hy
    simpa only [B,dite_eq_left hy] using he

section Polarized
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M N : Model E} {e : E ≃ₗ[ℂ] E} {d : ℕ}

/-- The two polarized models need not have the same Hermitian form. -/
private def sendFlag (e : E ≃ₗ[ℂ] E) (lo : N.lo = M.lo) (hi : N.hi = M.hi)
    (iso : ∀ u v, N.h (e u) (e v) = M.h u v) (Q : Flag M) : Flag N where
  fil i := (Q.fil i).map e.toLinearMap
  pos := by
    constructor
    · exact fun _ _ h ↦ Submodule.map_mono (Q.pos.anti h)
    · simp [lo,Q.pos.top]
    · simp [hi,Q.pos.bot]
    · rintro i _ ⟨v, hv, rfl⟩ hn h
      change 0 < _ * (N.h (e v) (e v)).re
      rw [iso]
      refine Q.pos.pos i v hv (by rintro rfl; exact hn (map_zero _)) fun w hw ↦ ?_
      rw [← iso]; exact h _ ⟨w,hw,rfl⟩

private theorem horizontal_carries {f : Cn d → Flag M} {q : Cn d → Flag N} {x : Cn d}
    (hf : HAt f x) (he : ∀ᶠ y in 𝓝 x, Carries e (f y) (q y)) : HAt q x where
  rank i := by
    have hr : ∀ᶠ y in 𝓝 x, finrank ℂ ((q y).fil i) = finrank ℂ ((f y).fil i) := by
      filter_upwards [he] with y hy
      have hm : ((f y).fil i).map e.toLinearMap = (q y).fil i := by
        ext v
        obtain ⟨w,rfl⟩ := e.surjective v
        rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, hy]
      exact (e.ofSubmodules _ _ hm).finrank_eq.symm
    filter_upwards [hr,hf.rank i] with y hy h
    rw [hy,hr.self_of_nhds]; exact h
  lift i v hv := by
    obtain ⟨w,rfl⟩ := e.surjective v
    obtain ⟨s,hs,hsx,hd⟩ := hf.lift i w ((he.self_of_nhds i w).mp hv)
    refine ⟨e ∘ s, ⟨(e.toContinuousLinearEquiv.analyticAt _).comp hs.hol,
      (he.and hs.mem).mono fun _ h ↦ (h.1 i _).mpr h.2⟩, congrArg e hsx, fun a ↦ ?_⟩
    have ha : fderiv ℂ (e ∘ s) x a = e (fderiv ℂ s x a) := DFunLike.congr_fun
      (e.toContinuousLinearEquiv.hasFDerivAt.comp x hs.hol.differentiableAt.hasFDerivAt).fderiv a
    rw [ha]; exact (he.self_of_nhds _ _).mpr (hd _)

private theorem norm_carries {Q : Flag M} {R : Flag N} (he : Carries e Q R)
    (hs : N.steps = M.steps) (iso : ∀ u v, N.h (e u) (e v) = M.h u v) (v : E) :
    hodgeNorm R (e v) = hodgeNorm Q v := by
  simp only [hodgeNorm,hodgeSq,hs,Flag.mass,he.graded_projection iso,iso]

/-- Sum the projected Schwarz estimates. No orthogonality of the output
blocks, tensor norm, or choice of coordinates on the sheet is needed. -/
private theorem uniform_single {s ρ : ℝ} (M : Model E) (hs : 0 < s) (hsρ : s < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} (A : Finset (Fin n)) (q : Cn n → Flag M),
      (∀ z ∈ logBox A ρ, HAt q z) → ∀ z ∈ logSubbox A s, ∀ w : Cn n, ‖w‖ ≤ 1 → ∀ v,
        hodgeNorm (q z) (lowering q z w v) ≤ K * hodgeNorm (q z) v := by
  choose C hC using fun i ↦ uniform_lowering_logBox M i hs hsρ
  have hp : 0 ≤ ∑ i ∈ M.steps, C i := Finset.sum_nonneg fun i _ ↦ (hC i).1.le
  refine ⟨1 + ∑ i ∈ M.steps, C i, add_pos_of_pos_of_nonneg zero_lt_one hp, ?_⟩
  intro n A q hq z hz w hw v
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (show 0 ≤ hodgeNorm (q z) v from Real.sqrt_nonneg _))
  rw [Finset.sum_mul, ← norm_hodgeCoords]
  conv_lhs => rw [← (q z).sum_Q v]
  rw [map_sum,map_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_hodgeCoords]
  exact (hC i).2 A q hq z hz w hw v

private theorem norm_lowering_carries {f : Cn d → Flag M} {q : Cn d → Flag N} {z : Cn d}
    (hf : HAt f z) (hq : HAt q z) (iso : ∀ u v, N.h (e u) (e v) = M.h u v)
    (he : ∀ᶠ y in 𝓝 z, Carries e (f y) (q y)) (hs : N.steps = M.steps) (w : Cn d) (v : E)
    {K : ℝ} (hu : hodgeNorm (q z) (lowering q z w (e v)) ≤ K * hodgeNorm (q z) (e v)) :
    hodgeNorm (f z) (lowering f z w v) ≤ K * hodgeNorm (f z) v := by
  have hl := lowering_marked (F := f) (H := q) hf hq iso he w
  have hn := norm_carries he.self_of_nhds hs iso
  rw [hl,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,hn,hn] at hu
  exact hu
end Polarized

attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top

variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {r : F.Restriction} {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} {h : PureFrameGrading.Compatible b G F.A F.q}
    {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom] {π : A ⟶ P.O} {m : ℕ}
    {D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m}

local notation "𝓘" => r.ResolvedPluckerChart h D
local notation "E₀" => chartSpace G b F.A F.q F.i₀
local notation "Δ" => D.boundary.divisor
variable {d : ℕ} {c : Cn d → D.Z.ratPt} {s ρ : ℝ} {B : Finset (Fin d)}

/-- Over a simply connected parameter space in the complement of the *selected*
divisor, use one polarization, even if the plot meets arbitrarily many charts. -/
private theorem flatPeriod
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (p : X → D.Z.ratPt) (hp : Continuous p) (hoff : ∀ x, (p x).val.support ∉ Δ) (x₀ : X) :
    ∃ (J : 𝓘) (q : X → Flag J.model), ∀ (I : 𝓘) x, p x ∈ I.W →
      ∃ e : E₀ ≃ₗ[ℂ] E₀, (∀ u v, J.model.h (e u) (e v) = I.model.h u v) ∧
        ∀ᶠ y in 𝓝 x, Carries e (I.patch.flag (p y)) (q y) := by
  classical
  let W (I : 𝓘) := p ⁻¹' I.W
  have ho (I : 𝓘) : IsOpen (W I) := I.opened.preimage hp
  have cover (x : X) : ∃ I : 𝓘, x ∈ W I := by
    obtain ⟨I,he,_⟩ := through r h D (hoff x) Filter.univ_mem
    exact ⟨I,show p x ∈ I.W by rw [← he]; exact I.mem⟩
  choose U hu using cover
  let T (I J : 𝓘) (x : X) (hi : x ∈ W I) (hj : x ∈ W J) := I.change J (p := p x) hi hj
  obtain ⟨g,hg₀,hg⟩ := flatGauge W ho U hu T
    (fun I J K _ hi hj hk ↦ I.change_comp J K hi hj hk)
    (fun I J x hi hj ↦ (hp.tendsto x).eventually (I.change_germ J hi hj)) x₀
  let H (x : X) (u v : E₀) := (U x).model.h ((g x).symm u) ((g x).symm v)
  have hH (I : 𝓘) (a : E₀ ≃ₗ[ℂ] E₀) (y : X) (hy : y ∈ W I)
      (ha : g y = (T (U y) I y (hu y) hy).trans a) (u v : E₀) :
      H y u v = I.model.h (a.symm u) (a.symm v) := by
    unfold H
    rw [ha,LinearEquiv.trans_symm,LinearEquiv.trans_apply,LinearEquiv.trans_apply]
    rw [← ((U y).preserves I (p := p y) (hu y) hy).2]
    simp only [T,LinearEquiv.apply_symm_apply]
  have hl : IsLocallyConstant H := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨a,ha⟩ := hg (U x) x (hu x)
    filter_upwards [(ho _).eventually_mem (hu x), ha] with y hy he
    funext u v
    exact (hH _ a y hy (he hy) u v).trans (hH _ a x (hu x) (ha.self_of_nhds (hu x)) u v).symm
  have hform (x : X) (u v : E₀) : (U x₀).model.h u v = H x u v := by
    rw [hl.apply_eq_of_preconnectedSpace x x₀]
    unfold H; rw [hg₀]; rfl
  have iso (x : X) (u v : E₀) : (U x₀).model.h (g x u) (g x v) = (U x).model.h u v := by
    rw [hform x]; simp only [H,LinearEquiv.symm_apply_apply]
  let q (x : X) : Flag (U x₀).model :=
    sendFlag (M := (U x).model) (g x) rfl rfl (iso x) ((U x).patch.flag (p x))
  have hq (x : X) : Carries (g x) ((U x).patch.flag (p x)) (q x) := by
    intro i v
    simp only [q,sendFlag,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  refine ⟨U x₀,q,?_⟩
  intro I x hi
  obtain ⟨a,ha⟩ := hg I x hi
  refine ⟨a, ?_, ?_⟩
  · intro u v
    rw [hform x,hH I a x hi (ha.self_of_nhds hi),LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
  · filter_upwards [(ho I).eventually_mem hi, ha] with y hy he
    intro i v
    obtain ⟨w,rfl⟩ := (T (U y) I y (hu y) hy).surjective v
    rw [← LinearEquiv.trans_apply, ← he hy, hq]
    exact (((U y).preserves I (p := p y) (hu y) hy).1 i w).symm

open private graphPlot_horizontal from DengGraphHorizontal

private theorem horizontal_marking (hs : 0 < s) (hsρ : s < ρ)
    (hc : HolOn c (logBox B ρ)) (hoff : ∀ z ∈ logBox B ρ, (c z).val.support ∉ Δ) :
    ∃ (J : 𝓘) (Q : Cn d → Flag J.model), (∀ z ∈ logBox B ρ, HAt Q z) ∧
      ∀ (I : 𝓘) z, z ∈ logBox B ρ → c z ∈ I.W →
        ∃ e : E₀ ≃ₗ[ℂ] E₀, (∀ u v, J.model.h (e u) (e v) = I.model.h u v) ∧
          ∀ᶠ y in 𝓝 z, Carries e ((I.patch.flag ∘ c) y) (Q y) := by
  classical
  let X := logBox B ρ
  let z₀ : X := ⟨_,logCenter_mem B hs hsρ⟩
  let : ContractibleSpace X := (logBox_convex B).contractibleSpace ⟨z₀.val,z₀.property⟩
  let : LocallyPathConnectedSpace X := (logBox_convex B).locallyPathConnectedSpace
  obtain ⟨J,q,hq⟩ := flatPeriod (r := r) (h := h) (D := D) (X.domRestrict c)
    (continuousOn_iff_continuous_domRestrict.mp hc.continuousOn)
    (fun z ↦ hoff z.val z.property) z₀
  let Q (z : Cn d) : Flag J.model := if hz : z ∈ X then q ⟨z,hz⟩ else q z₀
  have rep (I : 𝓘) (z : Cn d) (hz : z ∈ X) (hi : c z ∈ I.W) :
      ∃ e : E₀ ≃ₗ[ℂ] E₀, (∀ u v, J.model.h (e u) (e v) = I.model.h u v) ∧
        ∀ᶠ y in 𝓝 z, Carries e ((I.patch.flag ∘ c) y) (Q y) := by
    obtain ⟨e,iso,he⟩ := hq I ⟨z,hz⟩ hi
    refine ⟨e,iso,?_⟩
    filter_upwards [(logBox_open B).isOpenMap_subtype_val.image_mem_nhds he] with y hy
    obtain ⟨⟨w,hw⟩,ht,rfl⟩ := hy
    have hw' : w ∈ X := hw
    change Carries e (I.patch.flag (c w)) (Q w)
    unfold Q; rw [dite_eq_left hw']; exact ht
  have hor (z : Cn d) (hz : z ∈ X) : HAt Q z := by
    obtain ⟨I,he,_⟩ := through r h D (hoff z hz) Filter.univ_mem
    have hi : c z ∈ I.W := by rw [← he]; exact I.mem
    obtain ⟨_,_,hg⟩ := rep I z hz hi
    exact horizontal_carries (f := I.patch.flag ∘ c) (q := Q) (graphPlot_horizontal I hi (hc hz)) hg
  exact ⟨J,Q,hor,rep⟩

/-- The norm estimate uses the actual differential, acting on the entire
fibre of the polarized variation in the indicated marking. -/
def SingleBound (I : 𝓘) (p : D.Z.ratPt) (u : Tg p) (K : ℝ) : Prop :=
  ∀ v : E₀, hodgeNorm (I.patch.flag p) (differential I.patch.flag p u v) ≤
    K * hodgeNorm (I.patch.flag p) v

omit [IsOpenImmersion j.hom] in
private theorem bound_of_marked (I J : 𝓘) (Q : Cn d → Flag J.model) {z : Cn d}
    (hi : c z ∈ I.W) (hc : HolAt c z) (hq : HAt Q z) (e : E₀ ≃ₗ[ℂ] E₀)
    (iso : ∀ u v, J.model.h (e u) (e v) = I.model.h u v)
    (he : ∀ᶠ y in 𝓝 z, Carries e ((I.patch.flag ∘ c) y) (Q y)) (w : Cn d)
    {K : ℝ} (hu : ∀ v, hodgeNorm (Q z) (lowering Q z w v) ≤ K * hodgeNorm (Q z) v) :
    I.SingleBound (c z) (dHol c z ((tgModel z).symm w)) K := by
  intro v
  have hd := I.graphDifferential_plot (p := c z) (c := c) (t := z) hi hc rfl w
  rw [dHol'_rfl] at hd
  rw [hd]
  exact norm_lowering_carries (M := I.model) (N := J.model) (K := K)
    (f := I.patch.flag ∘ c) (q := Q) (e := e) (z := z)
    (graphPlot_horizontal I hi hc) hq iso he (J.steps_eq.trans I.steps_eq.symm) w v (hu (e v))

/-- One constant works for every marking through every point in the
smaller box. There need not be a single chart containing the plot. -/
theorem graphDifferential_logBox (hs : 0 < s) (hsρ : s < ρ)
    (hc : HolOn c (logBox B ρ)) (hoff : ∀ z ∈ logBox B ρ, (c z).val.support ∉ Δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ logSubbox B s, ∀ I : 𝓘, c z ∈ I.W →
      ∀ w : Cn d, ‖w‖ ≤ 1 → I.SingleBound (c z) (dHol c z ((tgModel z).symm w)) K := by
  obtain ⟨J,Q,hor,rep⟩ := horizontal_marking (r := r) (h := h) (D := D) hs hsρ hc hoff
  obtain ⟨K,hK,hu⟩ := uniform_single J.model hs hsρ
  refine ⟨K,hK,?_⟩
  intro z hz I hi w hw
  have hz' := logSubbox_subset (A := B) hs hsρ hz
  obtain ⟨e,iso,he⟩ := rep I z hz' hi
  exact bound_of_marked I J Q (c := c) (z := z) hi (hc hz') (hor z hz') e iso he w
    (hu B Q hor z hz w hw)

omit [IsOpenImmersion j.hom] in
private theorem bound_scaled (I : 𝓘) (z : Cn d) {K R : ℝ} (hR : 0 < R)
    (hu : ∀ w : Cn d, ‖w‖ ≤ 1 → I.SingleBound (c z) (dHol c z ((tgModel z).symm w)) K)
    {p : D.Z.ratPt} (ep : c z = p) (w : Cn d) (hw : ‖w‖ ≤ R) :
    I.SingleBound p (dHol' c ep ((tgModel z).symm w)) (R * K) := by
  subst p
  rw [dHol'_rfl]
  intro v
  have hw' : ‖(R : ℂ)⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hR.le,inv_mul_le_iff₀ hR,mul_one]
    exact hw
  have hv := hu _ hw' v
  rw [map_smul,map_smul,map_smul,LinearMap.smul_apply,GeneralSNC.hodgeNorm_complex,
    norm_inv,Complex.norm_real,Real.norm_of_nonneg hR.le,inv_mul_le_iff₀ hR,← mul_assoc] at hv
  exact hv

section Coordinates
variable {Z : SchFT ℂ} {E : Set Z.X} {y : Z.ratPt} {φ : Z.ratPt → Cn d}

/-- Work with the actual selected divisor. Translations are made *before*
taking the log cover, and only the coordinates vanishing at `y` are deleted. -/
private theorem coordinate_cover (a : Equation E y) (hE : IsClosed E)
    (hφ : HolIsoAt φ y) (ha : ∀ p, a.evalFn p = ∏ i, φ p i) :
    ∃ (B : Finset (Fin d)) (ρ : ℝ) (g : Cn d → Z.ratPt), 0 < ρ ∧
      (∀ i ∈ B, φ y i = 0) ∧ HolOn g (logBox B ρ) ∧
      (∀ z ∈ logBox B ρ, (g z).val.support ∉ E) ∧
      (∀ z ∈ logBox B ρ, φ (g z) = φ y + logProjection B z) ∧
      ∀ s : ℝ, 0 < s → ∀ᶠ p in 𝓝 y, p.val.support ∉ E →
        ∃ z ∈ logSubbox B s, g z = p := by
  classical
  obtain ⟨ψ,hψ,hl,hr⟩ := hφ.exists_inverse
  have hy : ψ (φ y) = y := hl.self_of_nhds
  let B := Finset.univ.filter fun i ↦ φ y i = 0
  have hb (i) : i ∈ B ↔ φ y i = 0 := by simp [B]
  have hn : ∀ᶠ q in 𝓝 (φ y), ∀ i ∉ B, q i ≠ 0 := by
    refine eventually_all.mpr fun i ↦ ?_
    by_cases hi : i ∈ B
    · exact Eventually.of_forall fun _ h ↦ False.elim (h hi)
    · exact ((continuous_apply i).continuousAt.eventually_ne (mt (hb i).mpr hi)).mono
        fun _ h _ ↦ h
  have ht : Tendsto ψ (𝓝 (φ y)) (𝓝 y) := by
    simpa only [hy] using hψ.continuousAt.tendsto
  have hq := (hψ.eventually.and hr).and (hn.and (ht.eventually (a.eventually_off_iff hE)))
  obtain ⟨ρ,hρ,hball⟩ := Metric.eventually_nhds_iff.mp hq
  let u (z : Cn d) := φ y + logProjection B z
  have hmem (z) (hz : z ∈ logBox B ρ) : dist (u z) (φ y) < ρ := by
    rw [dist_eq_norm,show u z - φ y = logProjection B z by simp [u]]
    exact (pi_norm_lt_iff hρ).mpr fun i ↦ (logProjection_mem hρ hz i).1
  refine ⟨B,ρ,ψ ∘ u,hρ,fun i hi ↦ (hb i).mp hi,?_,?_,?_,?_⟩
  · intro z hz
    have ha : AnalyticAt ℂ u z := analyticAt_const.add (logProjection_analytic B z)
    exact (hball (hmem z hz)).1.1.comp (holAt_of_analyticAt ha)
  · intro z hz
    obtain ⟨⟨_,he⟩,hunit,hoff⟩ := hball (hmem z hz)
    change φ (ψ (u z)) = u z at he
    apply hoff.mpr
    rw [ha,he]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases hi : i ∈ B
    · simpa only [u,Pi.add_apply,(hb i).mp hi,zero_add] using (logProjection_mem hρ hz i).2 hi
    · exact hunit i hi
  · exact fun z hz ↦ (hball (hmem z hz)).1.2
  · intro s hs
    filter_upwards [hl,a.eventually_off_iff hE,hφ.holAt.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (φ y) hs)] with p hp hoff hm hpe
    have hne := hoff.mp hpe
    rw [ha,Finset.prod_ne_zero_iff] at hne
    have hm' : dist (φ p) (φ y) < s := hm
    rw [dist_eq_norm,pi_norm_lt_iff hs] at hm'
    have hn' (i) (hi : i ∈ B) : (φ p - φ y) i ≠ 0 := by
      simpa only [Pi.sub_apply,(hb i).mp hi,sub_zero] using hne i (Finset.mem_univ i)
    have hx : φ p - φ y ∈ sncBox B s := fun i ↦ ⟨hm' i,hn' i⟩
    have hx' : φ p - φ y ∈ sncSubbox B s := fun i ↦ ⟨(hm' i).le,hn' i⟩
    refine ⟨_,logWindow_subbox (logBranch_window hx'),?_⟩
    simp only [Function.comp_apply,u,logProjection_branch hx,add_sub_cancel]
    exact hp

/-- All components of a logarithmic vector lift simultaneously. On a
nonvanishing axis `i` the lifted component retains the factor `φ p i`. -/
private theorem lift_log_field {g : Cn d → Z.ratPt} {z o : Cn d} {p : Z.ratPt}
    (hg : HolAt g z) (ho : ∀ i ∈ B, o i = 0)
    (he : ∀ᶠ q in 𝓝 z, φ (g q) = o + logProjection B q)
    (hp : g z = p) (hi : HolIsoAt φ p) (u : Tg p) (b : Cn d)
    (hu : ∀ i, derHol φ p u i = φ p i * b i) :
    ∃ w : Cn d, ‖w‖ ≤ max 1 ‖φ p‖ * ‖b‖ ∧ dHol' g hp ((tgModel z).symm w) = u := by
  subst p
  let w : Cn d := fun i ↦ if i ∈ B then -(b i) else φ (g z) i * b i
  have hr : 0 < max 1 ‖φ (g z)‖ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨w, (pi_norm_le_iff_of_nonneg (mul_nonneg hr.le (norm_nonneg b))).mpr ?_, ?_⟩
  · intro i
    by_cases h : i ∈ B
    · simp only [w,ite_eq_left h,norm_neg]
      exact (norm_le_pi_norm b i).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · simp only [w,ite_eq_right h,norm_mul]
      exact mul_le_mul ((norm_le_pi_norm (φ (g z)) i).trans (le_max_right _ _))
        (norm_le_pi_norm b i) (norm_nonneg _) hr.le
  · rw [dHol'_rfl]
    apply ((bijective_derHol_iff ..).mpr hi.bijective_dHol).1
    have ha : AnalyticAt ℂ (fun q ↦ o + logProjection B q) z :=
      analyticAt_const.add (logProjection_analytic B z)
    have hd : fderiv ℂ (fun q ↦ o + logProjection B q) z = fderiv ℂ (logProjection B) z :=
      ((logProjection_analytic B z).differentiableAt.hasFDerivAt.const_add o).fderiv
    rw [← LinearMap.comp_apply, ← derHol_comp hi.holAt hg, derHol_congr he,
      derHol_tgModel_symm (holAt_of_analyticAt ha), hd]
    funext i
    rw [logProjection_fderiv,hu]
    by_cases h : i ∈ B
    · simp only [w,ite_eq_left h,neg_neg,he.self_of_nhds,Pi.add_apply,ho i h,zero_add,logProjection]
    · simp only [w,ite_eq_right h]
end Coordinates

variable {y : D.Z.ratPt} {U : Set D.Z.ratPt}

/-- Uniform in every marking, every vector in the fibre, and *all* tangent
vectors with bounded `dlog` coordinates. No regularity of the choice of these
vectors on the punctured neighbourhood is needed. -/
theorem graphDifferential_logCoordinates (a : Equation Δ y) {φ : D.Z.ratPt → Cn d}
    (hφ : HolIsoAt φ y) (ha : ∀ p, a.evalFn p = ∏ i, φ p i) {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 y, p.val.support ∉ Δ → ∀ (u : Tg p) (b : Cn d),
      ‖b‖ ≤ C → (∀ i, derHol φ p u i = φ p i * b i) →
        ∀ I : 𝓘, p ∈ I.W → I.SingleBound p u K := by
  obtain ⟨B,ρ,g,hρ,hB,hg,hoff,he,hcov⟩ := coordinate_cover a D.active_snc.isClosed hφ ha
  obtain ⟨s,hs,hsρ⟩ := exists_between hρ
  obtain ⟨K,hK,hbound⟩ := graphDifferential_logBox (r := r) (h := h) (D := D) hs hsρ hg hoff
  let R := ‖φ y‖ + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  have hRC := mul_pos (zero_lt_one.trans_le hR) hC
  refine ⟨R * C * K,mul_pos hRC hK,?_⟩
  filter_upwards [hcov s hs,hφ.eventually,
    hφ.holAt.continuousAt.norm.tendsto.eventually_lt_const (lt_add_one _)] with p hp hi hm
  intro hp' u b hb hu I hI
  obtain ⟨z,hz,ep⟩ := hp hp'
  have hz' := logSubbox_subset (A := B) hs hsρ hz
  have hh : ∀ᶠ q in 𝓝 z, φ (g q) = φ y + logProjection B q :=
    ((logBox_open B).eventually_mem hz').mono he
  obtain ⟨w,hw,rfl⟩ := lift_log_field (hg hz') hB hh ep hi u b hu
  have hw' : ‖w‖ ≤ R * C := hw.trans
    (mul_le_mul (max_le hR hm.le) hb (norm_nonneg _) (zero_le_one.trans hR))
  exact bound_scaled I (c := g) z hRC (hbound z hz I (by rwa [ep])) ep w hw'

open Deng.BlockRead OAI.NumberTheory.Transcendence.PeriodRelations.Picard

/-- Specialization to the project's regular logarithmic coframes. A single
constant works on a neighbourhood, even for the coordinates which are units. -/
theorem graphDifferential_logFrame {w : Fin d → D.Z.X.Raw} (hw : y ∈ logFrameLocus Δ w)
    {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 y, p.val.support ∉ Δ → ∀ (u : Tg p) (b : Cn d),
      ‖b‖ ≤ C → (∀ i, derHol (logFrameCoords w) p u i = logFrameCoords w p i * b i) →
        ∀ I : 𝓘, p ∈ I.W → I.SingleBound p u K := by
  have hr : D.Z.X.RegAt y.val.support (∏ i, w i) :=
    (D.Z.X.regAtSubring y.val.support).prod_mem fun i _ ↦ hw.1 i
  let a : Equation Δ y := ⟨_,hr,by rw [Finset.prod_apply]; exact hw.2.eqn⟩
  exact graphDifferential_logCoordinates (r := r) (h := h) (D := D) a
    (φ := logFrameCoords w) (holIsoAt_logFrame w hw) (fun p ↦ map_prod p.val.eval w Finset.univ) hC

open Deng.FilteredReadings.Coframe in
/-- At a punctured point the same marking and constant work simultaneously
for all coordinate fields dual to the actual logarithmic coframe. -/
theorem graphDifferential_logAxis_punct (U : Set D.Z.ratPt) {w : Fin d → D.Z.X.Raw}
    (hw : y ∈ logFrameLocus Δ w) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in punctOn Δ y U, ∃ I : 𝓘, p.val.val ∈ I.W ∧
      ∀ i, I.SingleBound p.val.val (logAxis w p.val.val i) K := by
  obtain ⟨K,hK,hb⟩ := graphDifferential_logFrame (r := r) (h := h) (D := D) hw zero_lt_one
  refine ⟨K,hK,?_⟩
  have ht := (punct_nhds Δ y).comp (punctOn_val Δ y U)
  filter_upwards [ht.eventually hb, ht.eventually
    ((isOpen_logFrameLocus D.active_snc w).eventually_mem hw)] with p hp hm
  obtain ⟨I,he,_⟩ := through r h D p.val.property Filter.univ_mem
  have hi : p.val.val ∈ I.W := by rw [← he]; exact I.mem
  refine ⟨I,hi,fun i ↦ hp p.val.property _ (Pi.single i 1) ?_ ?_ I hi⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    by_cases hji : j = i <;> simp [hji]
  · intro j
    refine (congrFun (derHol_logAxis hm i) j).trans ?_
    by_cases hji : j = i <;> simp [hji]

section LogSheaf
variable {Z : SchFT ℂ} {E : Set Z.X} {p : Z.ratPt} {w : Fin d → Z.X.Raw}
local notation "𝒪ₐ" => HolSheaf Z.ratPt
local notation "Ωₐ" => RingSh.Map.pullMod (Z.π.anHolMap cxPt) (logCotangent Z.π E)

/-- A raw section of the dual of the analytified logarithmic cotangent
sheaf. Its regularity at a given centre is `HomRegAt` there. -/
abbrev LogField (Z : SchFT ℂ) (E : Set Z.X) :=
  ∀ q : Z.ratPt, ((Z.π.anHolMap cxPt).pullMod (logCotangent Z.π E)) q →ₗ[(HolSheaf Z.ratPt) q]
    (HolSheaf Z.ratPt) q

/-- Restrict the functional to ordinary differentials and use the genuine
algebraic/analytic tangent comparison, without a preferred coframe. -/
def logFieldTangent (hs : Smooth Z.π) (X : LogField Z E) (q : Z.ratPt) : Tg q :=
  (LinearEquiv.ofBijective (Z.π.tgToTangent q) (Z.π.bijective_tgToTangent q)).symm
    (tangentOfLog ((fibreEval q).toSemilinearMap.comp (X q)))

private theorem field_coords (hs : Smooth Z.π) (X : LogField Z E)
    (hE : OAI.NumberTheory.Vojta.Geometry.SNC Z.π E) (hw : p ∈ logFrameLocus E w)
    (hp : p.val.support ∉ E) (i : Fin d) :
    derHol (logFrameCoords w) p (logFieldTangent hs X p) i =
      logFrameCoords w p i * fibreEval p (X p (logCoframeRaw hE w i p)) := by
  let δ : (Ωₐ) p →ₛₗ[fibreEval p] ℂ := (fibreEval p).toSemilinearMap.comp (X p)
  have ht : Z.π.tgToTangent p (logFieldTangent hs X p) = tangentOfLog δ :=
    (LinearEquiv.ofBijective (Z.π.tgToTangent p) (Z.π.bijective_tgToTangent p)).apply_symm_apply _
  have he := Scheme.Hom.tangentEval_tgToTangent (x := p) w hw.1 (logFieldTangent hs X p)
  rw [ht] at he
  change _ = _ * δ _
  rw [logCoframeRaw_eq_div hE hp hw, mul_div_cancel₀ _
    (show logFrameCoords w p i ≠ 0 from interior_ne hE hw.2 hp i)]
  exact (congrFun he i).symm

private theorem field_continuous (X : LogField Z E) (hX : (Ωₐ).HomRegAt (𝒪ₐ).self p X)
    (hE : OAI.NumberTheory.Vojta.Geometry.SNC Z.π E) (hw : p ∈ logFrameLocus E w) :
    ContinuousAt (fun q : Z.ratPt ↦ fun i ↦ fibreEval q (X q (logCoframeRaw hE w i q))) p := by
  apply continuousAt_pi.mpr
  intro i
  have h : (𝒪ₐ).RegAt p (fun q ↦ X q (logCoframeRaw hE w i q)) :=
    hX.regAt (logCoframeRaw_regOn hE w i hw)
  obtain ⟨f,hf,he⟩ := HolSheaf.regAt_iff.mp h
  apply hf.continuousAt.congr
  filter_upwards [hf.eventually,he] with q hq eq
  rw [← eq]
  exact (value_holGerm hq).symm
end LogSheaf

local notation "Ωₗ" => RingSh.Map.pullMod (D.Z.π.anHolMap cxPt) (logCotangent D.Z.π Δ)
local notation "𝒪ₗ" => HolSheaf D.Z.ratPt

/-- At any centre, including a crossing, a regular local section of the
logarithmic tangent sheaf gives a uniformly bounded single-factor Higgs
operator. The log chart is obtained from the selected SNC divisor. -/
theorem graphDifferential_logField (X : LogField D.Z Δ) (hX : (Ωₗ).HomRegAt (𝒪ₗ).self y X) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 y, p.val.support ∉ Δ → ∀ I : 𝓘, p ∈ I.W →
      I.SingleBound p (logFieldTangent D.smooth X p) K := by
  obtain ⟨z,hz⟩ := D.active_snc.exists_logChart y.val.support rfl
  choose w hw he using fun i ↦ D.Z.X.exists_regAt (z i)
  have hframe : y ∈ logFrameLocus Δ w := ⟨hw,by simp_rw [he]; exact hz⟩
  let b (q : D.Z.ratPt) := fun i ↦ fibreEval q (X q (logCoframeRaw D.active_snc w i q))
  have hb : ContinuousAt b y := field_continuous X hX D.active_snc hframe
  have hC : 0 < ‖b y‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  obtain ⟨K,hK,hbnd⟩ := graphDifferential_logFrame (r := r) (h := h) (D := D) hframe hC
  refine ⟨K,hK,?_⟩
  filter_upwards [hbnd,(isOpen_logFrameLocus D.active_snc w).eventually_mem hframe,
    hb.norm.tendsto.eventually_lt_const (lt_add_one _)] with p hp hm hle hnot
  exact hp hnot _ (b p) hle.le (field_coords D.smooth X D.active_snc hm hnot)

/-- The quantifiers for a single-fibre input to the action on filtered readings.
No marking, or a priori norm estimate in such a marking, is part of the input. -/
theorem graphDifferential_logField_punct (U : Set D.Z.ratPt) (X : LogField D.Z Δ)
    (hX : (Ωₗ).HomRegAt (𝒪ₗ).self y X) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in punctOn Δ y U, ∃ I : 𝓘, p.val.val ∈ I.W ∧
      I.SingleBound p.val.val (logFieldTangent D.smooth X p.val.val) K := by
  obtain ⟨K,hK,hb⟩ := graphDifferential_logField (r := r) (h := h) (D := D) X hX
  refine ⟨K,hK,?_⟩
  filter_upwards [((punct_nhds Δ y).comp (punctOn_val Δ y U)).eventually hb] with p hp
  obtain ⟨I,he,_⟩ := through r h D p.val.property Filter.univ_mem
  have hi : p.val.val ∈ I.W := by rw [← he]; exact I.mem
  exact ⟨I,hi,hp p.val.property I hi⟩

/-- Acting by a regular logarithmic field preserves subpower growth relative
to **any** boundary equation. Inputs may vary arbitrarily, and even the
marking may change from one punctured point to another. -/
theorem graphDifferential_logField_slow (X : LogField D.Z Δ)
    (hX : (Ωₗ).HomRegAt (𝒪ₗ).self y X) (a : Equation Δ y)
    (I : OffOn Δ U → 𝓘) (hi : ∀ᶠ p in punctOn Δ y U, p.val.val ∈ (I p).W)
    (v : OffOn Δ U → E₀) (hv : Slow (punctOn Δ y U) (fun p ↦ a.radius p.val.val)
      (fun p ↦ hodgeNorm ((I p).patch.flag p.val.val) (v p))) :
    Slow (punctOn Δ y U) (fun p ↦ a.radius p.val.val) (fun p ↦
      hodgeNorm ((I p).patch.flag p.val.val) (differential (I p).patch.flag p.val.val
        (logFieldTangent D.smooth X p.val.val) (v p))) := by
  obtain ⟨K,hK,hb⟩ := graphDifferential_logField (r := r) (h := h) (D := D) X hX
  apply (hv.bounded_mul (b := fun _ ↦ K) hK (Eventually.of_forall fun _ ↦ le_rfl)
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)).mono
  filter_upwards [((punct_nhds Δ y).comp (punctOn_val Δ y U)).eventually hb,hi] with p hp hm
  exact hp p.val.property (I p) hm (v p)

end SelectedFrame.Restriction.ResolvedPluckerChart
end Positive.Active
end
