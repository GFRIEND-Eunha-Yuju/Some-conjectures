import GenusBaseEstimate40
import GenusGraph40
import GenusPullGauge40

/-! # Real-weight markings after removal of omitted axes

Round on the sheet, not on the base. The resulting adapted frames are
matched to the actual double line map through `sheetInv`. Removing the
omitted components preserves this compact representative. At crossings
the remaining scalar test is both necessary and sufficient.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback PolyDisc
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open Deng Deng.MetricCocycle
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc FinitePatch.sm
  FinitePatch.irr FinitePatch.ne WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  SelectedFrame.Restriction.top WindowCompletion.inc SheetModel.integral SheetModel.smooth
  SheetModel.proj SheetModel.inc IsProjective.isProper

namespace Deng.HolCocycle
universe u
variable {X : Type} [TopologicalSpace X] [Plots X] {I : Type u}
    {Y : SchFT ℂ} {E : Set Y.X} (C : HolCocycle X I)
    (a : Off E → X) (ha : ∀ p, HolAt a p)

/-- The analytic representative is fixed in advance. Match its actual local
frames to the gauge cocycle, including their values, not just their ratios. -/
private theorem offFrames (hE : IsClosed E) {n : ℕ} {T : HolLine (Off E)}
    (j : FramePull a (C.line ^ n) T 1) (m : I → X → ℝ) (w : X → ℝ)
    (hm : ∀ i x, x ∈ C.domain i → m i x = ‖vals (C.frame i).val x‖ ^ 2 * w x)
    (hg : (C.pullAlong a ha).HasLogGauge (fun i ↦ m i ∘ a)) :
    HasFrames E T (((fun x ↦ Real.sqrt (w x)) ^ n) ∘ a) := by
  let D := C.pullAlong a ha
  have hval (i : I) (p : Off E) (hp : p ∈ D.domain i) :
      vals (D.frame i).val p = vals (C.frame i).val (a p) := by
    rw [D.value_frame hp,C.value_frame (show a p ∈ C.domain i from hp)]
    rfl
  have hm' (i : I) (p : Off E) (hp : p ∈ D.domain i) :
      (m i ∘ a) p = ‖vals (D.frame i).val p‖ ^ 2 * (w ∘ a) p := by
    rw [hval i p hp]; exact hm i (a p) hp
  have h := D.power_frames _ n hm' (D.rounded_gauge _ hE hg n)
  choose u hu using fun i ↦ j (C.frame i ^ n)
  have eq (i : I) (p : Off E) (hp : p ∈ D.domain i) :
      vals (D.frame i ^ n).val p = vals (u i).val p := by
    rw [(hu i p).2,Pi.one_apply,one_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
      map_pow,map_pow,Pi.pow_apply,Pi.pow_apply,hval i p hp]
  obtain ⟨s,hs,he⟩ := match_frames (D.line ^ n) T D.domain D.opened D.cover
    (fun i ↦ D.frame i ^ n) u
    (fun i p hp ↦ (D.regular hp).pow n)
    (fun i p hp ↦ (hu i p).1 ((C.regular hp).pow n))
    (fun i k p hi hk ↦ by rw [eq i p hi,eq k p hk])
  have one (p : Off E) : vals s.val p = 1 := by
    obtain ⟨i,hi⟩ := D.cover p
    exact mul_right_cancel₀ (vals_ne (D.frame i ^ n) p)
      ((he i p hi).trans (by rw [one_mul,eq i p hi]))
  intro y hy
  obtain ⟨V,t,ho,hV,ht,hb⟩ := h y hy
  refine ⟨V,s*t,ho,hV,fun p hp ↦ ?_,?_⟩
  · rw [← hs,Units.val_mul]
    exact LineBundle.regAt_principal_mul.mpr (ht p hp)
  · have heq : MetricCocycle.length (((fun x ↦ Real.sqrt (w x)) ^ n) ∘ a) (s*t) =
        MetricCocycle.length ((fun p ↦ Real.sqrt ((w ∘ a) p)) ^ n) t := by
      funext p
      simp only [MetricCocycle.length,Units.val_mul,map_mul,Pi.mul_apply,one,one_mul,Function.comp_apply,
        Pi.pow_apply]
    rw [heq]; exact hb
end Deng.HolCocycle

namespace Deng.MetricCocycle
variable {Y : SchFT ℂ} {D E : Set Y.X} {K : HolLine (Off D)} {T : HolLine (Off E)}
    {w : Off D → ℝ} {v : Off E → ℝ} {g : Off E → ℂ} {A : Y.X.Line}

/-- A genuine marking provides a trial at each mixed point, with the selected
radius. This implication does not require any full-boundary estimate. -/
theorem Prolongs.trial_on_mixed (i : D ⊆ E) (j : FramePull (forgetOff i) K T g)
    (e : ∀ q, w (forgetOff i q) = ‖g q‖ * v q) (h : Prolongs D K w A) : MixedTrial D T v := by
  obtain ⟨_,hp⟩ := h
  intro x hx a
  obtain ⟨U,_,u,ho,hu,_,hr,ha⟩ := hp x
  obtain ⟨t,ht⟩ := j u
  refine ⟨t,?_,?_⟩
  · filter_upwards [punct_mem E (ho.mem_nhds hu)] with q hq using (ht q).1 (hr _ hq).1
  · have eq : MetricCocycle.length v t = MetricCocycle.length w u ∘ forgetOff i := by
      funext q
      simp only [Function.comp_apply,MetricCocycle.length,(ht q).2,norm_mul,e]; ring
    rw [eq]
    have hq : Tendsto (forgetOff i) (punct E x) (punct D x) := by
      apply tendsto_comap_iff.mpr
      exact (punct_val E x).mono_right (nhdsWithin_mono _ (fun _ hp h ↦ hp (i h)))
    obtain ⟨hs,α,B,hα,hB,hb⟩ := ha x hu hx.1 a
    refine ⟨?_,α,B,hα,hB,hq.eventually hb⟩
    intro ε hε
    obtain ⟨C,hC,hc⟩ := hs ε hε
    exact ⟨C,hC,hq.eventually hc⟩
end Deng.MetricCocycle

namespace SelectedFrame.Restriction
open GriffithsPatch
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
open Filter Topology
section Sheet
variable {Y : SchFT ℂ} {π : Y ⟶ P.O} {m : ℕ}
    (B : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) m)
local notation "Δ" => B.boundary.divisor
local notation "E₁" => B.μ.hom ⁻¹' W.edge
local notation "ι₁" => forgetOff (Y := B.Z) (E := E₁) B.boundary.subset
local notation "v₁" => r.resolvedWeight h W B
local notation "β₀" => HolSheaf.map B.baseOpen B.baseHol
local notation "ι₀" => HolSheaf.map B.sheetInv B.sheetInvHol

local notation "Σₑ" => mixedEdge Δ (Set.range B.w.hom)ᶜ
local notation "w₁" n => (baseWeight h W ^ n) ∘ restrictMap B.μ W.edge

/-- In every degree obtain the actual compact line on the full model, and
identify *exactly* when that same line carries the selected marking. The
criterion applies to existence as well as to this specific representative. -/
theorem markedTop_real_criterion (hg : BaseEstimate h W) (n : ℕ) :
    ∃ N : B.Z.X.Line, Prolongs (E₁) ((ι₀).lineMap ((β₀).lineMap ((baseCocycle h W).line ^ n))) (w₁ n) N ∧
      ((∃ M, r.MarkedTop h W B n M) ↔ ∀ x : B.Z.ratPt, x.val.support ∈ (Σₑ) → TrialAt h W B n x) ∧
      ((∃ M, r.MarkedTop h W B n M) → r.MarkedTop h W B n N) := by
  let C := baseCocycle h W
  let w := fun p ↦ baseMetric h W (C.anchor p) p
  have hm : ∀ i p, p ∈ C.domain i → baseMetric h W i p = ‖vals (C.frame i).val p‖ ^ 2 * w p := by
    intro i p hi
    rw [C.value_frame hi]; exact baseMetric_glue h W _ _ _ hi (C.mem_anchor p)
  have hfull := HolCocycle.HasLogGauge.pull_full (C := C) (m := baseMetric h W) hg
    W.snc.isClosed B.μ B.full_snc
  have hf : HasFrames (E₁) ((ι₀).lineMap ((β₀).lineMap ((baseCocycle h W).line ^ n))) (w₁ n) := C.offFrames _ (HolCocycle.hol_restrict B.μ W.edge)
    B.full_snc.isClosed (B.base_frames _) _ w hm hfull
  have hv' (q : Off (E₁)) := pow_pos (baseWeight_pos h W (restrictMap B.μ W.edge q)) n
  obtain ⟨N,hp⟩ := MetricCocycle.prolong B.full_snc ((ι₀).lineMap ((β₀).lineMap ((baseCocycle h W).line ^ n))) (w := w₁ n) hv' hf
  obtain ⟨g,hg⟩ := r.compare_powers h W B (v₁) (r.resolvedWeight_pos h W B)
    (r.resolvedWeight_sq h W B)
  have hj := B.selected_frames (hg n).1
  have eq (p : Off (E₁)) : ((v₁) ^ n) ((ι₁) p) =
      ‖vals (g ^ n).val (B.sheetInv p)‖ * (baseWeight h W ^ n) (restrictMap B.μ W.edge p) := by
    have e := (hg n).2 (B.sheetInv p)
    rw [B.sheetInv_base,show B.activeOpen (B.sheetInv p) = (ι₁) p from
      Subtype.ext (B.sheetInv_active p)] at e
    exact e
  have hv (p : Off Δ) := pow_pos (r.resolvedWeight_pos h W B p) n
  have hc := r.griffiths_regularWeight h B (v₁) (r.resolvedWeight_pos h W B)
    (r.resolvedWeight_sq h W B) n
  have hedge : (E₁) = (Set.range B.w.hom)ᶜ := complement_of_square B.square
  have need : (∃ M, r.MarkedTop h W B n M) → MixedTrial Δ ((ι₀).lineMap ((β₀).lineMap ((baseCocycle h W).line ^ n))) (w₁ n) := by
    rintro ⟨M,hM⟩
    exact Prolongs.trial_on_mixed B.boundary.subset hj eq hM
  have give : MixedTrial Δ ((ι₀).lineMap ((β₀).lineMap ((baseCocycle h W).line ^ n))) (w₁ n) → r.MarkedTop h W B n N :=
    hp.remove_mixed B.full_snc B.active_snc B.boundary.subset hv hv' hc hj eq
  refine ⟨N,hp,⟨fun hM x hx ↦ need hM x ?_, fun ht ↦ ⟨N,give ?_⟩⟩,give ∘ need⟩
  · rw [hedge]; exact hx
  · intro x hx
    rw [hedge] at hx
    exact ht x hx

/-- No mixed complex points: every degree admits a selected marking, without
any separation condition on the monodromy spectrum. -/
theorem markedTop_no_mixed (hg : BaseEstimate h W)
    (hm : ∀ x : B.Z.ratPt, x.val.support ∉ (Σₑ)) (n : ℕ) :
    ∃ N, r.MarkedTop h W B n N := by
  obtain ⟨N,_,ht,_⟩ := r.markedTop_real_criterion h W B hg n
  exact ht.mpr fun x hx ↦ (hm x hx).elim

/-- On curves the separation condition is automatic. -/
theorem markedTop_real_curve (hd : topologicalKrullDim B.Z.X ≤ 1) (n : ℕ) :
    ∃ N, r.MarkedTop h W B n N := by
  apply r.markedTop_no_mixed h W B (r.baseEstimate_arbitrary h W) _ n
  have hc : IsClosed ((Set.range B.w.hom)ᶜ \ Δ) :=
    closed_of_curve_boundary B.snc_w_compl hd Set.sdiff_subset
  intro x hx
  exact (hc.closure_eq ▸ hx.2 : x.val.support ∈ (Set.range B.w.hom)ᶜ \ Δ).2 hx.1

end Sheet
end SelectedFrame.Restriction
end Positive.Active
end
