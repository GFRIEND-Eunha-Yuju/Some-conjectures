import DengBaseVolume
import DengSatCollars

/-! # Recovering graph curvature on compact subsets

A reduced boundary section pays for the fractional residue of a marked
power. The polar weight is glued to a collar metric, leaving any prescribed
compact subset of the open locus untouched. Only the *fixed* costs of
this construction are divided out when taking roots.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

open Deng Deng.MetricCocycle OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT
open Deng.SmoothMetric
open OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
set_option maxHeartbeats 5000000
open Scheme.IdealSheafData Analytic.Form Deng.SatSingular
open scoped ContDiff

namespace Deng.SmoothMetric
section
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    {L M : HolLine Y} {α β : Form Y} {φ ψ : Y → ℝ}

/-- Keep track of the actual weight, not just the existence of a metric. -/
theorem represents_quotient (a : (frames (L * M)).Represents φ α)
    (b : (frames L).Represents ψ β) : (frames M).Represents (φ - ψ) (α - β) := by
  intro x g hg
  obtain ⟨f,hf⟩ := (frames L).cover x
  let U := (frames L).dom f ⊓ (frames M).dom g
  obtain ⟨u,hu,du⟩ := a.local_on (U := U) (f := f*g) (by
    rintro y ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩
    exact ⟨p*q,hp.mul hq,map_mul vals _ _⟩)
  obtain ⟨v,hv,dv⟩ := b.local_on (U := U) (f := f) (fun _ h ↦ h.1)
  refine ⟨U,u-v,⟨hf,hg⟩,hu.deg.sub hv.deg,fun y hy ↦ ?_,?_⟩
  · rw [value_sub,hu.eq _ hy,hv.eq _ hy,← Complex.ofReal_sub,Pi.sub_apply,Pi.mul_apply,
      ← lns,lns_mul ((frames L).ne_zero hy.1) ((frames M).ne_zero hy.2)]
    congr 1; ring
  · rw [ddbar, map_sub, map_sub, smul_sub, ← ddbar, ← ddbar, du, dv, map_sub]
end
end Deng.SmoothMetric
namespace SelectedFrame.GriffithsPatch
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
open OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] discreteGL discreteGL_spec IsProjective.isProper
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
variable {d m : ℕ} {A E : W.T.X.Line} {τ : KForm W.T.ratPt}
open Q478.Twelve.PolarizedDifferential
open private weight_frame weight_smooth test_potential edge_frame edgeValue edge_ne ratioSq
  ratio_zero diagonal_of_germ from DengBasePositive
open private smooth_log smooth_sq good_frame background from DengSatSingular
local notation "Ω" => Off W.edge
local notation "𝓘" => F.GriffithsPatch P.wholeRefinement
local notation "Tst" => W.T.holLine cxPt (boundaryLine W.edge)
local notation "wt" => baseWeight h W
local notation "imagePt" => (W.j.pt : P.O.ratPt → W.T.ratPt)

private theorem disc_contact {x : P.O.ratPt} {I : 𝓘} (hi : x ∈ I.domain h)
    {γ : ℂ → P.O.ratPt} (hγ : HolAt γ 0) (h₀ : γ 0 = x) :
    Contact (fun t ↦ -Real.log (I.metric h (γ t))) := by
  subst x
  have hq := horizontal_of_disc (φ := γ) (q := I.D.flags h) (I.horizontal_flags h) hγ
    (I.in_sheet h hi) (P.O.π.hasDim_an (γ 0))
  obtain ⟨a,ha,hl⟩ := discLevi_pluckerMetric (F := I.D.flags h ∘ γ) hq (I.in_graph h hi)
  apply Contact.of_limit ha
  simp only [zero_add] at hl
  exact hl

private theorem good_graph {g : Ω → ℂ} {φ : W.T.ratPt → ℝ}
    {Q : Set W.T.ratPt → (HolSheaf Ω).Rawˣ → Prop}
    (hg : Presents W.edge ((baseCocycle h W).line ^ d) A g Q)
    (hw : ∀ p : Ω, φ p.val = -Real.log ((‖g p‖ * wt p ^ d) ^ 2))
    (y : W.T.ratPt) (hy : y.val.support ∉ W.edge) : Good (frames (W.T.holLine cxPt A)) φ y := by
  obtain ⟨x,rfl⟩ := (W.j.mem_range_analytic_pt y).mpr (not_not.mp hy)
  obtain ⟨j,hj,ej,-⟩ := (W.j.holIsoAt_pt x).exists_chart_subset Filter.univ_mem
  obtain ⟨I,_,hi⟩ := cover F P.wholeRefinement h x
  rw [← ej]
  obtain ⟨V,u,v,ho,hx,hu,hv,-⟩ := hg (j x)
  let r := (baseCocycle h W).frame I
  let q := fun z : W.T.ratPt => W.embed (j.symm z)
  let a := fun z => vals r.val (q z) ^ d / g (q z)
  have em (z : W.T.ratPt) (hz : z ∈ j.target) : (q z).val = z := by
    change W.j.pt (j.symm z) = z
    rw [← ej]; exact j.right_inv hz
  have hq : HolAt q (j x) := regAt_subtype.mpr
    ((W.j.regAt_pt _).comp (j.symm_regAt (j.map_source hj)))
  have hr : q (j x) ∈ (baseCocycle h W).domain I := by
    change W.inside (W.embed (j.symm (j x))) ∈ I.domain h
    rwa [W.inside_embed,j.left_inv hj]
  have huv := holAt_ratio (show ((baseCocycle h W).line ^ d).RegAt (q (j x))
    (r ^ d : (HolSheaf Ω).Rawˣ) from ((baseCocycle h W).regular hr).pow d)
    (hv (q (j x)) (by rw [em _ (j.map_source hj)]; exact hx)).1
  intro f hf
  have hf' := (frames (W.T.holLine cxPt A)).ratio (show (frames (W.T.holLine cxPt A)).frame
    (vals u.val) (j x) from ⟨u,hu _ hx,rfl⟩) hf
  have ha : HolAt (a / f) (j x) := by
    apply ((huv.comp hq).mul hf').congr
    filter_upwards [ho.eventually_mem hx,j.open_target.eventually_mem (j.map_source hj),
      (frames (W.T.holLine cxPt A)).persist hf] with z hz hz' hzf
    have he := em z hz'
    change (vals (r ^ d : (HolSheaf Ω).Rawˣ).val / vals v.val) (q z) *
      (vals u.val z / f z) = (vals r.val (q z) ^ d / g (q z)) / f z
    rw [Pi.div_apply,(hv (q z) (by rwa [he])).2,he,Units.val_pow_eq_pow_val,map_pow,Pi.pow_apply]
    field_simp [vals_ne u z,hg.ne (q z),(frames (W.T.holLine cxPt A)).ne_zero hzf]
  have hne (z) : a z ≠ 0 := div_ne_zero (pow_ne_zero _ (vals_ne r _)) (hg.ne _)
  have hn : (a / f) (j x) ≠ 0 := div_ne_zero (hne _) ((frames (W.T.holLine cxPt A)).ne_zero hf)
  have hs := j.symm_regAt (j.map_source hj)
  have hi' : j.symm (j x) ∈ I.domain h := by rwa [j.left_inv hj]
  have he : (fun z => (d : ℝ) * -Real.log (I.metric h (j.symm z)) + lns ((a / f) z))
      =ᶠ[𝓝 (j x)] fun z => φ z - lns (f z) := by
    filter_upwards [j.open_target.eventually_mem (j.map_source hj),
      hs.continuousAt.eventually ((I.isOpen_domain h).eventually_mem hi'),
      (frames (W.T.holLine cxPt A)).persist hf] with z hz hi'' hfz
    have eq := weight_frame h W hg.ne hw (I := I) (x := j.symm z) hi''
    rw [← ej,j.right_inv hz] at eq
    have hfn := (frames (W.T.holLine cxPt A)).ne_zero hfz
    have hl := lns_mul (div_ne_zero (hne z) hfn) hfn
    rw [div_mul_cancel₀ _ hfn] at hl
    change φ z - lns (a z) = _ at eq
    rw [Pi.div_apply,← eq]; linarith only [hl]
  constructor
  · have hv' := smooth_log (smooth_sq ha.smoothAt) (pow_pos (norm_pos_iff.mpr hn) 2).ne'
    exact (((regAt_const (c := (d : ℝ))).mul ((weight_smooth h hi').comp hs.smoothAt)).add hv').congr he
  · intro γ hγ h₀
    have hs' : HolAt j.symm (γ 0) := by rw [h₀]; exact hs
    have ha' : HolAt (a / f) (γ 0) := by rw [h₀]; exact ha
    have hn' : (a / f) (γ 0) ≠ 0 := by rwa [h₀]
    have hc := disc_contact h hi' (hs'.comp hγ) (by simp only [Function.comp_apply,h₀])
    have hγt : Tendsto γ (𝓝 0) (𝓝 (j x)) := by rw [← h₀]; exact hγ.continuousAt.tendsto
    exact ((hc.scale (Nat.cast_nonneg d)).add (Contact.lns_of_unit (ha'.comp hγ).analyticAt hn')).congr
      (hγt.eventually he)

local notation "adapt" => (fun (n : ℕ) V v => Adapted W.edge V (MetricCocycle.length (wt ^ n) v))

private theorem polar_weight {g : Ω → ℂ}
    (hg : Presents W.edge ((baseCocycle h W).line ^ d) A g (adapt d)) :
    ∃ ρ : W.T.ratPt → ℝ,
      (∀ y : W.T.ratPt, y.val.support ∉ W.edge → Good (frames (W.T.holLine cxPt A * Tst)) ρ y) ∧
      (∀ (ψ : W.T.ratPt → ℝ) (p : Ω),
        Real.log (ratioSq W.edge g (wt ^ d) ψ p) = ρ p.val - ψ p.val) ∧
      (∀ ψ η, (frames (W.T.holLine cxPt A * Tst)).Represents ψ η →
        ∀ y : W.T.ratPt, y.val.support ∈ W.edge → Tendsto (fun z => ρ z - ψ z) (away W.edge y) atBot) := by
  classical
  let φ := fun y : W.T.ratPt => if hy : y.val.support ∉ W.edge then
    -Real.log ((‖g ⟨y,hy⟩‖ * wt ⟨y,hy⟩ ^ d) ^ 2) else 0
  have hw (p : Ω) : φ p.val = -Real.log ((‖g p‖ * wt p ^ d) ^ 2) := dite_eq_left p.property
  obtain ⟨t,ht⟩ := edge_frame W.snc
  let ρ := fun z => φ z + lns (vals t.val z)
  have eq (ψ : W.T.ratPt → ℝ) (p : Ω) :
      Real.log (ratioSq W.edge g (wt ^ d) ψ p) = ρ p.val - ψ p.val := by
    have a := norm_pos_iff.mpr (edge_ne W.snc p)
    have b := mul_pos (norm_pos_iff.mpr (hg.ne p)) (pow_pos (baseWeight_pos h W p) d)
    rw [ratioSq,Pi.pow_apply,Real.log_mul (pow_pos (div_pos a b) 2).ne' (Real.exp_pos _).ne',
      Real.log_exp,div_pow,Real.log_div (pow_pos a _).ne' (pow_pos b _).ne']
    dsimp only [ρ,lns]; rw [hw p,(ht p).2]; ring
  refine ⟨ρ,fun y hy => ?_,eq,fun ψ η hm y hy => ?_⟩
  · exact (good_graph h W hg hw y hy).mul (good_frame (show (frames Tst).frame (vals t.val) y from
      ⟨t,(ht ⟨y,hy⟩).1,rfl⟩))
  · have hr := ratio_zero W.snc (fun p => pow_pos (baseWeight_pos h W p) d) hg hm hy
    have hpos : ∀ᶠ p in punct W.edge y, 0 < ratioSq W.edge g (wt ^ d) ψ p := by
      refine .of_forall fun p => ?_
      exact mul_pos (pow_pos (div_pos (norm_pos_iff.mpr (edge_ne W.snc p))
        (mul_pos (norm_pos_iff.mpr (hg.ne p)) (pow_pos (baseWeight_pos h W p) d))) _) (Real.exp_pos _)
    have he : Filter.map (fun p : Ω => p.val) (punct W.edge y) = away W.edge y := by
      apply Filter.map_comap_of_mem
      exact mem_of_superset self_mem_nhdsWithin fun z hz => ⟨⟨z,hz⟩,rfl⟩
    rw [← he,tendsto_map'_iff]
    exact (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hr,hpos⟩)).congr (eq ψ)

section Glue
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    {L₁ L₂ : HolLine Y} {α β : Form Y} {φ ψ ρ : Y → ℝ}

private theorem relative_continuous {y : Y} (hm : (frames L₁).Represents φ α)
    (hg : Good (frames L₁) ψ y) : ContinuousAt (fun z => φ z - ψ z) y := by
  obtain ⟨f,hf⟩ := (frames L₁).cover y
  obtain ⟨U,u,hy,_,he,_⟩ := hm y f hf
  have ht := Complex.continuous_re.continuousAt.comp (u.smoothOn_value hy).continuousAt
  apply (ht.sub (hg f hf).1.continuousAt).congr
  filter_upwards [U.isOpen.eventually_mem hy] with z hz
  simp only [Pi.sub_apply,Function.comp_apply,he z hz,Complex.ofReal_re,lns,sub_sub_sub_cancel_right]

/-- The auxiliary curvature `β` is fixed before prescribing the open weight,
the compact set or the positive weight near the boundary. -/
private theorem glue_relative [T2Space Y] [CompactSpace Y] {U V K : Set Y}
    (hφ : ∀ y, Good (frames L₁) φ y) (hb : (frames L₁).Represents φ β)
    (hu : IsOpen U) (hv : IsOpen V) (hc : Uᶜ ⊆ V) (hk : IsCompact K) (hku : K ⊆ U)
    (hi : ∀ y ∈ U, Good (frames L₂) ρ y)
    (hp : ∀ ξ η, (frames L₂).Represents ξ η → ∀ y ∉ U,
      Tendsto (fun z => ρ z - ξ z) (𝓝[U] y) atBot)
    (hg : ∀ y ∈ V, Good (frames (L₁ * L₂)) ψ y) :
    ∃ χ η, (frames L₂).Represents χ η ∧ Semipositive (η + β) ∧
      ∀ y ∈ K, χ =ᶠ[𝓝 y] ρ := by
  obtain ⟨V',ho,hsub,hcl⟩ := normal_exists_closure_subset hu.isClosed_compl
    (hv.inter hk.isClosed.isOpen_compl) (show Uᶜ ⊆ V ∩ Kᶜ from fun _ hy => ⟨hc hy,fun h => hy (hku h)⟩)
  obtain ⟨η,_,ξ,hξ⟩ := (frames (L₁ * L₂)).metric
  have hlim (y) (hy : y ∉ U) : Tendsto (fun z => φ z + ρ z - ψ z) (𝓝[U] y) atBot := by
    have h := hp _ _ (represents_quotient hξ hb) y hy
    have he := relative_continuous hξ (hg y (hc hy))
    apply (h.atBot_add (he.tendsto.mono_left nhdsWithin_le_nhds)).congr
    intro z; rw [Pi.sub_apply]; ring
  obtain ⟨χ,hχ,he,_⟩ := truncate hu ho hsub (fun y hy => (hφ y).mul (hi y hy))
    (fun y hy => hg y (hcl (subset_closure hy)).1) hlim
  obtain ⟨ζ,hm,hs⟩ := metric_of_good hχ
  refine ⟨_,_,represents_quotient hm hb,by rwa [sub_add_cancel],fun y hy => ?_⟩
  filter_upwards [isClosed_closure.isOpen_compl.eventually_mem
    (show y ∈ (closure V')ᶜ from fun h => (hcl h).2 hy)] with z hz
  rw [Pi.sub_apply,he z (fun h => hz (subset_closure h)),add_sub_cancel_left]
end Glue

private theorem diagonal_on_graph {g : Ω → ℂ} {χ : W.T.ratPt → ℝ} {η : Form W.T.ratPt}
    (hg : Presents W.edge ((baseCocycle h W).line ^ d) A g (adapt d))
    (hm : (frames (W.T.holLine cxPt A * Tst)).Represents χ η)
    (x : P.O.ratPt) (heq : ∀ᶠ z in 𝓝 (imagePt x), ∀ p : Ω, p.val = z →
      Real.log (ratioSq W.edge g (wt ^ d) χ p) = 0)
    (j : Analytic.Chart P.O.ratPt W.T.ratPt) (hj : x ∈ j.source) (ej : ⇑j = W.j.pt)
    {s : ℕ} (c : Analytic.Chart P.O.ratPt (Cn s)) (hc : x ∈ c.source) (v : Cn s) :
    (flat (η.eval (j.symm.trans c).symm (c x)) v v).re = (d:ℝ) * graphDiagonal h c x v := by
  obtain ⟨I,_,hi⟩ := cover F P.wholeRefinement h x
  obtain ⟨U,u,hx,hu,he,ha⟩ := test_potential h W hg hm hi j hj ej
  let e := j.symm.trans c
  have hz : c x ∈ e.target := ⟨c.map_source hc,show c.symm (c x) ∈ j.source by rwa [c.left_inv hc]⟩
  have hpt : e.symm (c x) = imagePt x := by
    change j (c.symm (c x)) = _; rw [c.left_inv hc,ej]
  have hp : e.symm (c x) ∈ U := by rwa [hpt,← ej]
  rw [← hpt] at heq
  let a := fun y => (d : ℝ) * -Real.log (I.metric h (c.symm y))
  have hval : u.value ∘ e.symm =ᶠ[𝓝 (c x)] fun y => (a y : ℂ) := by
    have ht := (e.symm_regAt hz).continuousAt
    filter_upwards [ht.eventually (U.isOpen.eventually_mem hp),e.open_target.eventually_mem hz,
      ht.eventually heq] with y hy hy' hq
    have hzy : c.symm y ∈ j.source := hy'.2
    rw [Function.comp_apply,ha _ hy,hq _ (show (W.embed (j.symm (e.symm y))).val = e.symm y by
      change W.j.pt (j.symm (j (c.symm y))) = j (c.symm y); rw [j.left_inv hzy,ej]),sub_zero]
    change (↑((d : ℝ) * -Real.log (I.metric h (j.symm (j (c.symm y))))) : ℂ) = _
    rw [j.left_inv hzy]
  let t := dHol c.symm (c x) ((tgModel (c x)).symm v)
  have hl := I.metric_levi_limit h c (c.map_source hc) (by rwa [c.left_inv hc]) v
  have hlim : Tendsto (leviQuotient (fun s : ℂ => a (c x + s • v))) (𝓝[≠] 0)
      (𝓝 ((d : ℝ) * (levi F P.wholeRefinement h (c.symm (c x)) t t).re)) := by
    apply (hl.const_mul (d : ℝ)).congr
    intro s; simp only [a,leviQuotient]; ring
  rw [diagonal_of_germ hz hp hu he hval v hlim,Complex.ofReal_re,mul_div_assoc]
  rfl

/-- For a fixed boundary twist `T`, there is a *single* semipositive cost `β`.
For any marked degree with a good weight near the boundary, the corrected
line has a smooth metric bounded below by `-β` globally and with **exact**
graph diagonal throughout any prescribed compact set. In particular, no
compatibility of the marking with other tensor degrees is used here. -/
theorem graph_metric_of_collar (T : W.T.X.Line) :
    ∃ (B : W.T.X.Line) (β : Form W.T.ratPt), (frames (W.T.holLine cxPt B)).HasMetric β ∧
      Semipositive β ∧ ∀ (d : ℕ) (A : W.T.X.Line), BasePower h W d A →
      ∀ (V : Set W.T.ratPt) (ψ : W.T.ratPt → ℝ), IsOpen V →
      (∀ y : W.T.ratPt, y.val.support ∈ W.edge → y ∈ V) →
      (∀ y ∈ V, Good (frames (W.T.holLine cxPt (T * A))) ψ y) →
      ∀ K : Set P.O.ratPt, IsCompact K → ∃ η,
        (frames (W.T.holLine cxPt A * Tst)).HasMetric η ∧ Semipositive (η + β) ∧
        ∀ x ∈ K, ∀ j : Analytic.Chart P.O.ratPt W.T.ratPt, x ∈ j.source → ⇑j = W.j.pt →
          ∀ {s : ℕ} (c : Analytic.Chart P.O.ratPt (Cn s)), x ∈ c.source → ∀ v,
          (flat (η.eval (j.symm.trans c).symm (c x)) v v).re = (d:ℝ) * graphDiagonal h c x v := by
  obtain ⟨B,φ,ν,hφ,hν⟩ := background (boundaryLine W.edge / T)
  obtain ⟨β,hb,hs⟩ := metric_of_good hφ
  refine ⟨B,β,⟨φ,hb⟩,hs,fun d A ha V ψ hv hc hg K hk => ?_⟩
  obtain ⟨g,hg'⟩ := ha
  obtain ⟨ρ,hi,eq,hp⟩ := polar_weight h W hg'
  let U := {y : W.T.ratPt | y.val.support ∉ W.edge}
  have hu : IsOpen U := W.snc.isClosed.isOpen_compl.preimage
    (Scheme.pt.continuous_support.comp continuous_subtype_val)
  have hku : imagePt '' K ⊆ U := by
    rintro _ ⟨x,_,rfl⟩; exact (W.embed x).property
  have hνψ (y) (hy : y ∈ V) : Good (frames (W.T.holLine cxPt B * (W.T.holLine cxPt A * Tst)))
      (fun z => ν z + ψ z) y := by
    have h' := (hν y).mul (hg y hy)
    rw [← map_mul,mul_assoc,← mul_assoc (boundaryLine W.edge / T),div_mul_cancel,
      mul_comm (boundaryLine W.edge) A,map_mul,map_mul] at h'
    exact h'
  obtain ⟨χ,η,hm,hsemi,he⟩ := glue_relative hφ hb hu hv (fun _ hy => hc _ (not_not.mp hy))
    (hk.image (W.j.continuous_pt cxPt)) hku hi (fun ξ η hξ y hy => hp ξ η hξ y (not_not.mp hy)) hνψ
  refine ⟨η,⟨χ,hm⟩,hsemi,fun x hx j hj ej _ c hc v =>
    diagonal_on_graph h W hg' hm x ?_ j hj ej c hc v⟩
  filter_upwards [he _ ⟨x,hx,rfl⟩] with z hz
  intro p ep; rw [eq,ep,hz,sub_self]

section Scale
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    {α β η ζ : Form Y} {κ : KForm Y} {R ε : ℝ} {n : ℕ}

/-- Pay for both fixed twists from the same allowance. -/
private theorem pay_fixed (hn : 0 < n) (he : (n:ℂ) • α = η + -ζ) (ha : Curvature α)
    (hs : Semipositive (η + β)) (hb : Semipositive β)
    (hr : Strict (-(ζ + β) + (R:ℂ) • κ.form)) (hlt : R < n * ε) :
    Above α κ (-ε) ∧ ∀ {s : ℕ} (e : Analytic.Chart Y (Cn s)) (z : Cn s), z ∈ e.target →
      ∀ v, (flat (η.eval e.symm z) v v).re ≤ (n:ℝ) * ((flat (α.eval e.symm z) v v).re +
        ε * (flat (κ.form.eval e.symm z) v v).re) := by
  have ht := hr.add ((strict_kform κ).smul (sub_pos.mpr hlt))
  let δ := -(ζ + β) + (R:ℂ) • κ.form + (↑((n:ℝ) * ε - R) : ℂ) • κ.form
  have eq : (n:ℂ) • (α - (↑(-ε) : ℂ) • κ.form) = (η + β) + δ := by
    dsimp only [δ]; rw [smul_sub,he]; push_cast; module
  constructor
  · apply strict_of_cover (ha.sub ((curvature_kform κ).smul (-ε)))
    intro y
    obtain ⟨s,e,hy⟩ := CManifold.exists_dim y
    refine ⟨s,e,hy,fun v hv => ?_⟩
    have pos : 0 < (flat (((n:ℂ) • (α - (↑(-ε) : ℂ) • κ.form)).eval e.symm (e y)) v v).re := by
      rw [eq,eval_add,flat_apply,map_add,Complex.add_re,← flat_apply,← flat_apply]
      exact add_pos_of_nonneg_of_pos (hs e _ (e.map_source hy) v hv)
        (posCone_of (ht e _ (e.map_source hy)) v hv)
    rw [eval_smul,flat_apply,map_smul,smul_eq_mul,← Complex.ofReal_natCast,
      Complex.re_ofReal_mul,← flat_apply] at pos
    exact pos_of_mul_pos_right pos (by positivity)
  · intro s e z hz v
    by_cases hv : v = 0
    · simp [hv]
    have hle : (flat (η.eval e.symm z) v v).re ≤
        (flat (((n:ℂ) • (α - (↑(-ε) : ℂ) • κ.form)).eval e.symm z) v v).re := by
      rw [eq,eval_add,eval_add,flat_apply,flat_apply,map_add,map_add,Complex.add_re,Complex.add_re]
      simp only [← flat_apply]
      exact (le_add_of_nonneg_right (hb e z hz v hv)).trans
        (le_add_of_nonneg_right (posCone_of (ht e z hz) v hv).le)
    rw [eval_smul,flat_apply,flat_apply,map_smul,smul_eq_mul,← Complex.ofReal_natCast,
      Complex.re_ofReal_mul,eval_sub,eval_smul,map_sub,map_smul,Complex.sub_re,smul_eq_mul,
      Complex.re_ofReal_mul,neg_mul,sub_neg_eq_add] at hle
    simp only [← flat_apply] at hle
    exact hle
end Scale

/-- It is sufficient to have matching marked powers and boundary weights on
one common unbounded subsequence. No global sign, volume or generation is
assumed. The neighbourhood and the weight can change at each index. -/
theorem graphApproxOn_of_marked_collars {T : W.T.X.Line}
    (hseq : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ BasePower h W (d*n) (A ^ n) ∧
      ∃ (U : Set W.T.ratPt) (ψ : W.T.ratPt → ℝ), IsOpen U ∧
      (∀ y : W.T.ratPt, y.val.support ∈ W.edge → y ∈ U) ∧
      ∀ y ∈ U, Good (frames (W.T.holLine cxPt (T * A ^ n))) ψ y)
    {K : Set P.O.ratPt} (hk : IsCompact K) (s : ℕ) (κ : KForm W.T.ratPt) :
    GraphApproxOn h W K s κ A d := by
  obtain ⟨B,β,hb,hb',hmet⟩ := graph_metric_of_collar h W T
  obtain ⟨ζ,_,hz⟩ := (frames Tst).metric
  obtain ⟨R,hr⟩ := strict_large κ (Deng.SmoothMetric.inverse (metric_mul hz hb)).choose_spec.curvature
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (R / ε)
  obtain ⟨n,hn,hpow,U,ψ,hu,hc,hg⟩ := hseq N
  obtain ⟨η,hm,hs,he⟩ := hmet _ _ hpow U ψ hu hc hg K hk
  have hn' := Nat.zero_lt_of_lt hn
  have hn'' : (0:ℝ) < n := by exact_mod_cast hn'
  have hlt := (div_lt_iff₀ hε).mp (hN.trans (by exact_mod_cast hn : (N:ℝ) < n))
  have hroot := metric_mul hm (Deng.SmoothMetric.inverse hz)
  rw [mul_assoc,mul_inv_cancel, mul_one,map_pow] at hroot
  obtain ⟨α,ha,eq⟩ := metric_root hn' hroot
  obtain ⟨hglob,hwin⟩ := pay_fixed hn' eq ha.choose_spec.curvature hs hb' hr hlt
  refine ⟨α,ha,hglob,fun x hx j hj ej c hc v => ?_⟩
  have ht : c x ∈ (j.symm.trans c).target :=
    ⟨c.map_source hc,show c.symm (c x) ∈ j.source by rwa [c.left_inv hc]⟩
  have hle := hwin _ _ ht v
  rw [he x hx j hj ej c hc v,Nat.cast_mul,mul_comm (d:ℝ),mul_assoc] at hle
  exact le_of_mul_le_mul_left hle hn''

open private generated_an from DengSatCollars
open private good_of_generated from DengSatSingular

/-- For cofinally compatible markings, asking for local graph recovery on
any compactum costs nothing beyond weak positivity. The weak metric need
not be the period metric, even on a small open subset. -/
theorem graphApproxOn_iff_weak
    (hpow : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ BasePower h W (d*n) (A ^ n))
    {K : Set P.O.ratPt} (hk : IsCompact K) (s : ℕ) (κ : KForm W.T.ratPt) :
    GraphApproxOn h W K s κ A d ↔ Weak (W.T.holLine cxPt A) κ := by
  constructor
  · intro ha ε he
    obtain ⟨α,hα,hg,_⟩ := ha ε he
    exact ⟨α,hα,hg⟩
  · intro ha
    obtain ⟨T,ht⟩ := generated_of_weak W.T cxPt ha
    apply graphApproxOn_of_marked_collars h W (T := T) _ hk
    intro N
    obtain ⟨n,hn,hp⟩ := hpow N
    obtain ⟨ψ,hψ⟩ := good_of_generated (generated_an (ht n))
    exact ⟨n,hn,hp,Set.univ,ψ,isOpen_univ,fun _ _ => trivial,fun y _ => hψ y⟩

/-- A *single* marked degree with subpower growth of both the length and
its reciprocal in the same local frames. The second bound is stronger than
the fractional pole allowed for `BasePower`, but allows logarithmic growth.
This is not assumed of the fractional prolongations in other degrees. -/
def BalancedPower (d : ℕ) (A : W.T.X.Line) : Prop :=
  ∃ g, Presents W.edge ((baseCocycle h W).line ^ d) A g (fun U v =>
    Upper W.edge U (MetricCocycle.length (wt ^ d) v) ∧
    Upper W.edge U (fun p => (MetricCocycle.length (wt ^ d) v p)⁻¹))

private theorem slow_power {y : W.T.ratPt} (hy : y.val.support ∈ W.edge) (a : Equation W.edge y)
    {l : Ω → ℝ} (hl : ∀ p, 0 < l p) (hs : Slow (punct W.edge y) (fun p => a.radius p.val) l)
    (n : ℕ) : Slow (punct W.edge y) (fun p => a.radius p.val) (fun p => l p ^ n) := by
  have hc := a.holAt_evalFn.continuousAt.tendsto.norm
  rw [a.evalFn_zero W.snc.isClosed hy,norm_zero] at hc
  have ht := Slow.fintype_prod (f := fun (_ : Fin n) => l)
    ((punct_val _ _).eventually (a.pos W.snc.isClosed)) (B := 1) one_pos
    ((punct_nhds _ _).eventually ((hc.eventually_lt_const one_pos).mono fun _ h => h.le))
    (fun _ x => (hl x).le) (fun _ => hs)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using ht

/-- Here the assertion about tensor powers is proved, not inferred from
uniqueness of a prolongation in one degree. -/
theorem BalancedPower.powers (ha : BalancedPower h W d A) (n : ℕ) :
    BasePower h W (d*n) (A ^ n) := by
  obtain ⟨g,hg⟩ := ha
  refine ⟨g ^ n,fun y => ?_⟩
  obtain ⟨U,u,v,ho,hy,hu,hv,h₁,h₂⟩ := hg y
  refine ⟨U,u ^ n,v ^ n,ho,hy,?_,?_,?_⟩
  · intro z hz; rw [map_pow]; exact (hu z hz).pow n
  · intro p hp
    rw [pow_mul]
    refine ⟨(hv p hp).1.pow n,?_⟩
    simp only [Units.val_pow_eq_pow_val,map_pow,Pi.pow_apply,(hv p hp).2,mul_pow]
  · intro z hz hd a
    let l := MetricCocycle.length (wt ^ d) v
    have hl (p : Ω) : 0 < l p := mul_pos (norm_pos_iff.mpr (vals_ne v p))
      (pow_pos (baseWeight_pos h W p) d)
    have he : MetricCocycle.length (wt ^ (d*n)) (v ^ n) = fun p => l p ^ n := by
      funext p; simp only [l,MetricCocycle.length,Units.val_pow_eq_pow_val,map_pow,Pi.pow_apply,
        norm_pow,mul_pow,pow_mul]
    rw [he]
    obtain ⟨B,hB,hb⟩ := slow_power W hd a (fun p => inv_pos.mpr (hl p))
      (h₂ z hz hd a) n (1/2) (by norm_num)
    exact ⟨slow_power W hd a hl (h₁ z hz hd a) n,1/2,B,by norm_num,hB,by simpa only [inv_pow] using hb⟩

theorem BalancedPower.basePower (ha : BalancedPower h W d A) : BasePower h W d A := by
  simpa only [mul_one,pow_one] using ha.powers h W 1

/-- From an actual marking to the exponential bound used by the SNC
collar criterion. The exponential is the **inverse** squared length. -/
theorem BalancedPower.interior (ha : BalancedPower h W d A) :
    ∃ φ, (∀ y : W.T.ratPt, y.val.support ∉ W.edge → Good (frames (W.T.holLine cxPt A)) φ y) ∧
      SlowAtEdge W.edge A φ := by
  classical
  obtain ⟨g,hg⟩ := ha
  let φ := fun y : W.T.ratPt => if hy : y.val.support ∉ W.edge then
    -Real.log ((‖g ⟨y,hy⟩‖ * wt ⟨y,hy⟩ ^ d) ^ 2) else 0
  have hw (p : Ω) : φ p.val = -Real.log ((‖g p‖ * wt p ^ d) ^ 2) := dite_eq_left p.property
  refine ⟨φ,good_graph h W hg hw,fun y hy => ?_⟩
  obtain ⟨U,u,v,ho,hyU,hu,hv,_,hinv⟩ := hg y
  obtain ⟨a⟩ := equation_exists W.snc.isCartier y
  refine ⟨vals u.val,a,⟨u,hu _ hyU,rfl⟩,?_⟩
  have hr : Set.range (fun p : Ω => p.val) ∈ away W.edge y :=
    mem_of_superset self_mem_nhdsWithin fun z hz => ⟨⟨z,hz⟩,rfl⟩
  apply (Slow.comap_iff_of_mem hr _ _).mpr
  have hl (p : Ω) : 0 < MetricCocycle.length (wt ^ d) v p :=
    mul_pos (norm_pos_iff.mpr (vals_ne v p)) (pow_pos (baseWeight_pos h W p) d)
  apply (slow_power W hy a (fun p => inv_pos.mpr (hl p)) (hinv y hyU hy a) 2).mono
  filter_upwards [(punct_nhds _ _).eventually (ho.eventually_mem hyU)] with p hp
  have he := pow_pos (mul_pos (norm_pos_iff.mpr (hg.ne p)) (pow_pos (baseWeight_pos h W p) d)) 2
  have hu' := pow_pos (norm_pos_iff.mpr (vals_ne u p.val)) 2
  apply le_of_eq
  rw [Function.comp_apply,hw,Real.exp_sub,Real.exp_neg,Real.exp_log he,lns,Real.exp_log hu',
    MetricCocycle.length,(hv p hp).2,norm_mul,Pi.pow_apply,div_eq_mul_inv,← mul_inv,
    ← mul_pow,mul_right_comm,inv_pow]

/-- The regularization problem is equivalent to a problem only near the
boundary. Even the open neighbourhood can vary with the tensor degree. -/
theorem BalancedPower.graphApproxOn_iff_collars (ha : BalancedPower h W d A)
    {K : Set P.O.ratPt} (hk : IsCompact K) (s : ℕ) (κ : KForm W.T.ratPt) :
    GraphApproxOn h W K s κ A d ↔ ∃ T, FixedCollars W.edge A T := by
  constructor
  · intro hg
    have hw := (graphApproxOn_iff_weak h W (d := d) (A := A)
      (fun N => ⟨N+1,Nat.lt_succ_self N,ha.powers h W _⟩) hk s κ).mp hg
    obtain ⟨T,ht⟩ := generated_of_weak W.T cxPt hw
    exact ⟨T,fixedCollars_of_generated ht W.edge⟩
  · rintro ⟨T,ht⟩
    apply graphApproxOn_of_marked_collars h W (T := T) _ hk
    intro N
    obtain ⟨n,hn,U,m,u,ho,hc,hg⟩ := ht N
    exact ⟨n,hn,ha.powers h W n,U,fs u,ho,hc,fun y hy => (hg y hy).good⟩

/-- An intrinsic test on the reduced positive-dimensional boundary subvarieties.
In particular there is nothing to test on a finite boundary. -/
theorem BalancedPower.graphApproxOn_iff_strata (ha : BalancedPower h W d A)
    {K : Set P.O.ratPt} (hk : IsCompact K) (s : ℕ) (κ : KForm W.T.ratPt) :
    GraphApproxOn h W K s κ A d ↔ ∀ Z : Set W.T.X, IsClosed Z → IsIrreducible Z → Z ⊆ W.edge →
      Z.Infinite → Approximable ((boundaryIdeal Z).subschemeι.lineMap A) := by
  obtain ⟨φ,hi,hs⟩ := ha.interior h W
  exact (ha.graphApproxOn_iff_collars h W hk s κ).trans
    (fixedCollars_iff_strata W.snc.isClosed W.snc.isCartier hi hs)

/-- Only the individual components of an SNC presentation need to be tested.
The loss ratios, line bundles and good exponents are independent across them. -/
theorem BalancedPower.graphApproxOn_iff_snc (ha : BalancedPower h W d A)
    {ι : Type} {I : ι → W.T.X.IdealSheafData} (hI : W.T.π.SNC I)
    (hD : ∀ x, x ∈ W.edge ↔ ∃ j, x ∈ (I j).support)
    {K : Set P.O.ratPt} (hk : IsCompact K) (s : ℕ) (κ : KForm W.T.ratPt) :
    GraphApproxOn h W K s κ A d ↔ ∀ j, ∃ B : (I j).subscheme.Line,
      ∀ b : ℕ, ∃ p q : ℕ, b * p < q ∧
        (B ^ p * (I j).subschemeι.lineMap A ^ q).GloballyGenerated := by
  obtain ⟨φ,hi,hs⟩ := ha.interior h W
  exact (ha.graphApproxOn_iff_collars h W hk s κ).trans (fixedCollars_iff_snc_sublinear hI hD hi hs)

/-- There is one fixed positive window, independently of the required tolerance. -/
theorem BalancedPower.windowApprox (ha : BalancedPower h W d A) (hd : 0 < d)
    {s : ℕ} (hp : PureDim W.T.ratPt s) (κ : KForm W.T.ratPt)
    (hc : ∃ T, FixedCollars W.edge A T) : WindowApprox (W.T.holLine cxPt A) κ := by
  obtain ⟨K,hK,_,ht⟩ := compact_graph_test h W hp κ
  exact ht A d (by exact_mod_cast hd) ((ha.graphApproxOn_iff_collars h W hK s κ).mpr hc)

/-- Positive top mass of **every** smooth metric. There is no comparison of
analytic and algebraic volumes in this assertion. -/
theorem BalancedPower.mass_pos (ha : BalancedPower h W d A) (hd : 0 < d)
    (hp : PureDim W.T.ratPt (m+1)) (hc : ∃ T, FixedCollars W.edge A T)
    {α : Form W.T.ratPt} (hm : (frames (W.T.holLine cxPt A)).HasMetric α) :
    0 < (manifoldIntegral (α ^ (m+1))).re := by
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := W.T.π)
  obtain ⟨κ,_⟩ := FS.reference (ι := ι)
  exact (ha.windowApprox h W hd hp (kform W.T cxPt i κ) hc).mass_pos hp hm

/-- A comparison only on one specified pencil, not on all very ample lines,
suffices once the algebraic component tests have passed. -/
theorem BalancedPower.baseBig_of_snc (ha : BalancedPower h W d A) (hd : 0 < d)
    (hp : Numerical.Pure W.T.π (m+1)) {B : W.T.X.Line} (hb : B.IsVeryAmple W.T.π)
    (cmp : PencilBound W.T B A (m+1))
    {ι : Type} {I : ι → W.T.X.IdealSheafData} (hI : W.T.π.SNC I)
    (hD : ∀ x, x ∈ W.edge ↔ ∃ j, x ∈ (I j).support)
    (ht : ∀ j, ∃ T : (I j).subscheme.Line, ∀ b : ℕ, ∃ p q : ℕ, b * p < q ∧
      (T ^ p * (I j).subschemeι.lineMap A ^ q).GloballyGenerated) : BaseBig h W := by
  obtain ⟨φ,hi,hs⟩ := ha.interior h W
  have hc := (fixedCollars_iff_snc_sublinear hI hD hi hs).mpr ht
  have hp' : PureDim W.T.ratPt (m+1) := fun x => hp _ ▸ W.T.π.hasDim_an x
  obtain ⟨α,_,hm⟩ := (frames (W.T.holLine cxPt A)).metric
  exact ⟨d,A,hd,ha.basePower h W,big_of_pencil_mass W.T hp hb cmp hm (ha.mass_pos h W hd hp' hc hm)⟩

/-! ## Recover the marking rather than postulating it

Local clearing degrees need not agree. Compactness supplies one common
multiple; removable singularities transfer the two-sided estimate to the
actual algebraic prolongation, not just to a particular choice of gauges.
-/

private def balancedAt (d : ℕ) (y : W.T.ratPt) : Prop :=
  ∃ (U : Set W.T.ratPt) (v : (HolSheaf Ω).Rawˣ), IsOpen U ∧ y ∈ U ∧
    (∀ p : Ω, p.val ∈ U → ((baseCocycle h W).line ^ d).RegAt p v) ∧
    Upper W.edge U (MetricCocycle.length (wt ^ d) v) ∧
    Upper W.edge U (fun p => (MetricCocycle.length (wt ^ d) v p)⁻¹)

private theorem balancedAt_mul {y : W.T.ratPt} (ha : balancedAt h W d y) (n : ℕ) :
    balancedAt h W (d*n) y := by
  obtain ⟨U,v,ho,hy,hv,h₁,h₂⟩ := ha
  let l := MetricCocycle.length (wt ^ d) v
  have hl (p : Ω) : 0 < l p := mul_pos (norm_pos_iff.mpr (vals_ne v p))
    (pow_pos (baseWeight_pos h W p) d)
  have he : MetricCocycle.length (wt ^ (d*n)) (v ^ n) = fun p => l p ^ n := by
    funext p; simp only [l,MetricCocycle.length,Units.val_pow_eq_pow_val,map_pow,Pi.pow_apply,
      norm_pow,mul_pow,pow_mul]
  refine ⟨U,v ^ n,ho,hy,fun p hp => ?_,?_⟩
  · rw [pow_mul]; exact (hv p hp).pow n
  · rw [he]
    refine ⟨fun z hz hd a => slow_power W hd a hl (h₁ z hz hd a) n,fun z hz hd a => ?_⟩
    simpa only [inv_pow] using slow_power W hd a (fun p => inv_pos.mpr (hl p)) (h₂ z hz hd a) n

private theorem common_degree
    (hloc : ∀ y : W.T.ratPt, y.val.support ∈ W.edge → ∃ d : ℕ, 0 < d ∧ balancedAt h W d y) :
    ∃ d : ℕ, 0 < d ∧ ∀ y : W.T.ratPt, y.val.support ∈ W.edge → balancedAt h W d y := by
  let D := {y : W.T.ratPt | y.val.support ∈ W.edge}
  have hK : IsCompact D := (W.snc.isClosed.preimage
    (Scheme.pt.continuous_support.comp continuous_subtype_val)).isCompact
  apply hK.induction_on (p := fun S => ∃ d : ℕ, 0 < d ∧ ∀ y ∈ S, balancedAt h W d y)
  · exact ⟨1,one_pos,fun _ hy => False.elim hy⟩
  · rintro S T hst ⟨d,hd,ht⟩
    exact ⟨d,hd,fun y hy => ht y (hst hy)⟩
  · rintro S T ⟨d,hd,hs⟩ ⟨e,he,ht⟩
    refine ⟨d*e,Nat.mul_pos hd he,fun y hy => ?_⟩
    rcases hy with hy | hy
    · exact balancedAt_mul h W (hs y hy) e
    · rw [mul_comm]; exact balancedAt_mul h W (ht y hy) d
  · intro y hy
    obtain ⟨d,hd,U,v,ho,hu,hv,ht⟩ := hloc y hy
    exact ⟨U,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu),d,hd,
      fun z hz => ⟨U,v,ho,hz,hv,ht⟩⟩

/-- The ratio of a good local frame to an adapted frame extends. The
reverse ratio need not be bounded a priori, and is not used. -/
private theorem balanced_of_frames (ha : BasePower h W d A)
    (hloc : ∀ y : W.T.ratPt, y.val.support ∈ W.edge → balancedAt h W d y) :
    BalancedPower h W d A := by
  obtain ⟨g,hg⟩ := ha
  refine ⟨g,fun y => ?_⟩
  obtain ⟨U,u,v,ho,hy,hu,hv,had⟩ := hg y
  refine ⟨U,u,v,ho,hy,hu,hv,fun z hz hd a => (had z hz hd a).1,fun z hz hd a => ?_⟩
  obtain ⟨V,t,ho',hz',ht,ht₁,ht₂⟩ := hloc z hd
  have hw (p : Ω) : 0 < (wt ^ d) p := pow_pos (baseWeight_pos h W p) _
  have hb := belowPole_ratio_of_upper W.snc.isClosed ((baseCocycle h W).line ^ d)
    hw ht (fun p hp => (hv p hp).1) ht₁ had
  obtain ⟨q,hq,eq⟩ := ExtendCocycle.extend W.snc (ho'.inter ho)
    (fun p hp => holAt_ratio (ht p hp.1) (hv p hp.2).1) hb
  have hlim := (hq z ⟨hz',hz⟩).continuousAt.tendsto.norm.eventually_lt_const (lt_add_one _)
  have hle : ∀ᶠ p in punct W.edge z, ‖(vals t.val / vals v.val) p‖ ≤ ‖q z‖ + 1 := by
    filter_upwards [(punct_nhds _ _).eventually hlim,
      punct_mem W.edge ((ho'.inter ho).mem_nhds ⟨hz',hz⟩)] with p hp hp'
    rw [← eq _ hp']; exact hp.le
  have hs := (ht₂ z hz' hd a).bounded_mul (by positivity : 0 < ‖q z‖ + 1) hle
    (Eventually.of_forall fun p => inv_nonneg.mpr (mul_nonneg (norm_nonneg _) (hw p).le))
  apply hs.mono
  filter_upwards with p
  apply le_of_eq
  have ht' := norm_pos_iff.mpr (vals_ne t p)
  have hv' := norm_pos_iff.mpr (vals_ne v p)
  have hp := hw p
  rw [Pi.div_apply,norm_div,MetricCocycle.length,MetricCocycle.length]
  field_simp

open RoundGauge

/-- `BaseEstimate` with locally clearable weights. Neither a global bound on
the denominators nor an algebraic model or metric is part of this input. -/
def RationalBaseEstimate : Prop :=
  let C := baseCocycle h W
  ∀ y : W.T.ratPt, y.val.support ∈ W.edge →
    ∃ (a : Equation W.edge y) (r : ℕ) (φ : W.T.ratPt → Fin r → ℂ)
      (c : 𝓘 → Ω → ℂ) (l : Ω → ℝ) (b k t : Fin r → ℝ) (A B : ℝ) (n : ℕ),
      0 < n ∧ (∀ i, ∃ z : ℤ, (n:ℝ) * b i = z) ∧
      HolAt φ y ∧ (∀ p, a.evalFn p = ∏ i, φ p i) ∧ 0 < A ∧ 0 < B ∧
      ∀ᶠ p in punct W.edge y,
        (∀ i, p ∈ C.domain i → HolAt (c i) p ∧ c i p ≠ 0 ∧
          l p = ‖c i p‖ * Real.sqrt (baseMetric h W i p)) ∧
        (∀ i j, p ∈ C.domain i → p ∈ C.domain j → c i p * C.factor i j p = c j p) ∧
        l p ≤ A * logFrameSize (fun i => -b i) k (φ p.val) ∧
        (l p)⁻¹ ≤ B * logFrameSize b t (φ p.val)

theorem RationalBaseEstimate.estimate (hg : RationalBaseEstimate h W) : BaseEstimate h W := by
  intro y hy
  obtain ⟨a,r,φ,c,l,b,k,t,A,B,_,_,_,ht⟩ := hg y hy
  exact ⟨a,r,φ,c,l,b,k,t,A,B,ht⟩

private theorem RationalBaseEstimate.local_frame (hg : RationalBaseEstimate h W)
    (y : W.T.ratPt) (hy : y.val.support ∈ W.edge) :
    ∃ n : ℕ, 0 < n ∧ balancedAt h W n y := by
  let C := baseCocycle h W
  have hD := W.snc.isClosed
  obtain ⟨a,r,φ,c,l,b,k,t,A,B,n,hn,hi,hφ,he,hA,hB,hg'⟩ := hg y hy
  have h' := ((punct_val W.edge y).eventually (a.pos hD)).and hg'
  rw [punct,Deng.away,eventually_comap,eventually_nhdsWithin_iff] at h'
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (inter_mem (a.logLocus_mem hφ) h')
  have hp (p : Ω) (hv : p.val ∈ U) := (hU hv).2 p.property p rfl
  have hne (p : Ω) (hv : p.val ∈ U) (i : Fin r) : φ p.val i ≠ 0 := by
    have hpos := (hp p hv).1
    change 0 < a.radius p.val at hpos
    rw [a.radius_eq_prod_norm he] at hpos
    exact norm_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hpos.ne' i (Finset.mem_univ i))
  let g (p : Ω) := adjust (order b n) (φ p.val)
  let f (i : 𝓘) (p : Ω) := g p * c i p ^ n
  have hf (i) (p : Ω) (hv : p.val ∈ U) (hi : p ∈ C.domain i) : HolAt (f i) p ∧ f i p ≠ 0 := by
    obtain ⟨hc,hn,-⟩ := (hp p hv).2.1 i hi
    have hg : HolAt g p := (hol_adjust (hU hv).1.1 (hne p hv) (order b n)).comp regAt_subtype_val
    exact ⟨hg.mul (hc.pow _),mul_ne_zero (adjust_ne (hne p hv) _) (pow_ne_zero _ hn)⟩
  obtain ⟨v,hr,hv⟩ := C.power_frame n (ho.preimage continuous_subtype_val) f hf (by
    intro i j p hv hi hj
    dsimp only [f]
    rw [mul_assoc,← mul_pow,(hp p hv).2.2.1 i j hi hj])
  have hl (p : Ω) (hq : p.val ∈ U) : 0 ≤ l p := by
    rw [((hp p hq).2.1 (C.anchor p) (C.mem_anchor p)).2.2]
    exact mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have had := adapted_of_bounds hD a ho he (fun _ hv => (hU hv).1) l b k t hA hB hl
    (fun p hq => (hp p hq).2.2.2.1) (fun p hq => (hp p hq).2.2.2.2) n
  have hinv := adapted_of_bounds hD a ho he (fun _ hv => (hU hv).1) (fun p => (l p)⁻¹)
    (-b) t k hB hA (fun p hq => inv_nonneg.mpr (hl p hq))
    (fun p hq => by simpa only [Pi.neg_apply,neg_neg] using (hp p hq).2.2.2.2)
    (fun p hq => by rw [inv_inv]; exact (hp p hq).2.2.2.1) n
  have hord : order (-b) n = fun i => -order b n i := by
    funext i
    obtain ⟨z,hz⟩ := hi i
    rw [order,order,Pi.neg_apply,mul_neg,hz,← Int.cast_neg,Int.ceil_intCast,Int.ceil_intCast]
  have eq (p : Ω) (hq : p.val ∈ U) : MetricCocycle.length (wt ^ n) v p = ‖g p‖ * l p ^ n := by
    have hm : Real.sqrt (baseMetric h W (C.anchor p) p) =
        MetricCocycle.length wt (C.frame (C.anchor p)) p := by
      rw [baseWeight_sq h W _ p (C.mem_anchor p),Real.sqrt_sq]
      exact mul_nonneg (norm_nonneg _) (baseWeight_pos h W p).le
    rw [MetricCocycle.length,hv _ p hq (C.mem_anchor p)]
    dsimp only [f]
    rw [((hp p hq).2.1 _ (C.mem_anchor p)).2.2,hm,MetricCocycle.length,Pi.pow_apply,
      norm_mul,norm_mul,norm_pow,norm_pow,mul_pow,mul_pow,mul_assoc,mul_assoc]
  refine ⟨n,hn,U,v,ho,hu,hr,fun z hz hd e => ?_,fun z hz hd e => ?_⟩
  · apply (had z hz hd e).1.mono
    filter_upwards [punct_mem W.edge (ho.mem_nhds hz)] with p hq using (eq _ hq).le
  · apply (hinv z hz hd e).1.mono
    filter_upwards [punct_mem W.edge (ho.mem_nhds hz)] with p hq
    rw [eq p hq,mul_inv,← norm_inv,← inv_pow]
    dsimp only [g]
    rw [adjust_inv,hord]

/-- A degree is chosen before the algebraic representative. In every
multiple, *any* actual prolongation has the stronger two-sided growth. -/
theorem RationalBaseEstimate.clearing_degree (hg : RationalBaseEstimate h W) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, ∀ A : W.T.X.Line, BasePower h W (d*n) A →
      BalancedPower h W (d*n) A := by
  obtain ⟨d,hd,hf⟩ := common_degree h W (hg.local_frame h W)
  exact ⟨d,hd,fun n _ ha => balanced_of_frames h W ha (fun y hy => balancedAt_mul h W (hf y hy) n)⟩

/-- Non-vacuity, by the original algebraization and the common-degree lemma. -/
theorem RationalBaseEstimate.exists_balanced (hg : RationalBaseEstimate h W) :
    ∃ (d : ℕ) (A : W.T.X.Line), 0 < d ∧ BalancedPower h W d A := by
  obtain ⟨d,hd,hf⟩ := hg.clearing_degree h W
  obtain ⟨N,hN,-⟩ := baseFamily h W (hg.estimate h W)
  exact ⟨d,N d,hd,by simpa only [mul_one] using hf 1 _ (hN _)⟩

end SelectedFrame.GriffithsPatch

#print axioms Deng.SmoothMetric.represents_quotient
#print axioms SelectedFrame.GriffithsPatch.graph_metric_of_collar
#print axioms SelectedFrame.GriffithsPatch.graphApproxOn_of_marked_collars
#print axioms SelectedFrame.GriffithsPatch.graphApproxOn_iff_weak
#print axioms SelectedFrame.GriffithsPatch.BalancedPower
#print axioms SelectedFrame.GriffithsPatch.BalancedPower.powers
#print axioms SelectedFrame.GriffithsPatch.BalancedPower.basePower
#print axioms SelectedFrame.GriffithsPatch.BalancedPower.interior
#print axioms SelectedFrame.GriffithsPatch.BalancedPower.graphApproxOn_iff_collars
#print axioms SelectedFrame.GriffithsPatch.BalancedPower.graphApproxOn_iff_strata
#print axioms SelectedFrame.GriffithsPatch.BalancedPower.graphApproxOn_iff_snc
#print axioms SelectedFrame.GriffithsPatch.BalancedPower.windowApprox
#print axioms SelectedFrame.GriffithsPatch.BalancedPower.mass_pos
#print axioms SelectedFrame.GriffithsPatch.BalancedPower.baseBig_of_snc
#print axioms SelectedFrame.GriffithsPatch.RationalBaseEstimate
#print axioms SelectedFrame.GriffithsPatch.RationalBaseEstimate.estimate
#print axioms SelectedFrame.GriffithsPatch.RationalBaseEstimate.clearing_degree
#print axioms SelectedFrame.GriffithsPatch.RationalBaseEstimate.exists_balanced

end Positive.Active
end
