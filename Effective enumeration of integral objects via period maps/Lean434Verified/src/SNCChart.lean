import ArcMonodromy
import PuncturedLift

/-!
# SNC coordinates along projected arcs

Complete all the active local equations to a biholomorphic chart. Its inverse
on the complement of the coordinate hyperplanes lifts to the given open
immersion. Keeping the tangential coordinates of an arc and allowing its
normal coordinates to vary gives the required punctured polydisc.
-/

open AlgebraicGeometry CategoryTheory Filter Topology Metric
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData

namespace Positive.OrderComparison.Arc
open TransverseOrders
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

variable {Z Y O : SchFT ℂ} {μ : Z ⟶ Y} {E : Set Y.X}
    {ι : Type} {I : ι → Y.X.IdealSheafData} {n d : ℕ}

local notation "AChart" => OAI.NumberTheory.Transcendence.Analytic.Chart

/-- A projected arc takes values in the analytic fibre as a holomorphic germ. -/
theorem projected_germ (b : Arc μ E) :
    ∃ r : ℂ → Y.ratPt, HolAt r 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (r z).val = μ.hom.pt (b.p z) := by
  classical
  let f := μ.hom.pt ∘ b.p
  have hf : HolAt f 0 := (μ.hom.regAt_pt _).comp b.hol
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), Y.π.pt (f z) = Sp.pt (RingHom.id ℂ) :=
    b.basePoint.mono fun z h => (μ.pt_over _).trans h
  let r (z : ℂ) : Y.ratPt := if h : Y.π.pt (f z) = Sp.pt (RingHom.id ℂ) then
      ⟨f z, h⟩ else ⟨f 0, he.self_of_nhds⟩
  have eq : ∀ᶠ z in 𝓝 (0 : ℂ), (r z).val = f z := by
    filter_upwards [he] with z h
    simp [r, h]
  exact ⟨r, regAt_subtype.mpr (hf.congr (EventuallyEq.symm eq)), eq⟩

/-- Complete an arbitrary enumeration of the active SNC equations to a chart.
On its entire source the open complement is cut out by nonvanishing of the
normal coordinates. The local equations are retained as raw functions. -/
theorem snc_coordinates (x : Y.ratPt) (hs : Y.π.SNCAt x.val.support I)
    (hE : ∀ y, y ∈ E ↔ ∃ i, y ∈ (I i).support)
    (σ : Fin n ≃ Scheme.Hom.active x.val.support I) :
    ∃ (w : Fin n → Y.X.Raw) (d : ℕ) (e : AChart Y.ratPt ((Fin n → ℂ) × Cn d)),
      x ∈ e.source ∧ (e x).1 = 0 ∧
      (∀ i, Y.X.RegAt x.val.support (w i) ∧
        (I (σ i)).stalk x.val.support = Ideal.span {w i x.val.support}) ∧
      (∀ y i, (e y).1 i = y.val.eval (w i)) ∧
      ∀ y ∈ e.source, y.val.support ∉ E ↔ ∀ i, (e y).1 i ≠ 0 := by
  classical
  obtain ⟨w,hw⟩ := hs.exists_raw
  obtain ⟨hc,hr,_⟩ := hw.self_of_nhds
  obtain ⟨d,e,he,heq⟩ := (hc.reindex σ).exists_anChart (x := x) (w ∘ σ)
    (fun i => (hr (σ i)).1)
  have ht : Tendsto (fun y : Y.ratPt => y.val.support) (𝓝 x) (𝓝 x.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto x
  have near : ∀ᶠ y in 𝓝 x, (∀ i, y.val.support ∈ (I (σ i)).support ↔ (e y).1 i = 0) ∧
      (y.val.support ∉ E ↔ ∀ i, (e y).1 i ≠ 0) := by
    filter_upwards [ht.eventually hw] with y hy
    have eq (i : Fin n) : y.val.support ∈ (I (σ i)).support ↔ (e y).1 i = 0 := by
      rw [heq, Function.comp_apply, (I (σ i)).mem_support_iff_stalk_ne_top,
        (hy.2.1 (σ i)).2, Ne, Ideal.span_singleton_eq_top, ← y.val.eval_ne_zero_iff, not_ne_iff]
    refine ⟨eq, fun h i hi => h ((hE _).mpr ⟨σ i, (eq i).mpr hi⟩), ?_⟩
    intro h hyE
    obtain ⟨i,hi⟩ := (hE _).mp hyE
    obtain ⟨k,hk⟩ := σ.surjective ⟨i, hy.2.2 i hi⟩
    exact h k ((eq k).mp (by rw [hk]; exact hi))
  obtain ⟨s,hs',op,hxs⟩ := mem_nhds_iff.mp near
  refine ⟨w ∘ σ, d, e.restr s, ?_, ?_, fun i => hr (σ i), heq, ?_⟩
  · simpa [op.interior_eq] using And.intro he hxs
  · exact funext fun i => (near.self_of_nhds.1 i).mp (σ i).property
  · simp only [RegChart.restr_source, RegChart.coe_restr]
    exact fun _ hy => (hs' (interior_subset hy.2)).2

/-- The target of the chart with all normal coordinate planes removed. -/
def normalLocus (e : AChart Y.ratPt ((Fin n → ℂ) × Cn d)) : Set ((Fin n → ℂ) × Cn d) :=
  {q | q ∈ e.target ∧ ∀ i, q.1 i ≠ 0}

/-- The inverse in all tangential and normal variables, lifted to the open
complement. Both inverse identities hold on the indicated sets. -/
theorem punctured_inverse (j : O ⟶ Y) [IsOpenImmersion j.hom]
    (hj : E = (Set.range j.hom)ᶜ) (x : Y.ratPt)
    (e : AChart Y.ratPt ((Fin n → ℂ) × Cn d)) (hx : x ∈ e.source) (hz : (e x).1 = 0)
    (hE : ∀ y ∈ e.source, y.val.support ∉ E ↔ ∀ i, (e y).1 i ≠ 0) :
    ∃ ψ : (Fin n → ℂ) × Cn d → O.ratPt, ContinuousOn ψ (normalLocus e) ∧
      (∀ q ∈ normalLocus e, j.pt (ψ q) = e.symm q) ∧
      (∀ q ∈ normalLocus e, e (j.pt (ψ q)) = q) ∧
      ∀ p : O.ratPt, j.pt p ∈ e.source → e (j.pt p) ∈ normalLocus e ∧ ψ (e (j.pt p)) = p := by
  classical
  have hr (y : Y.ratPt) (hy : y ∈ e.source) :
      y ∈ Set.range j.pt ↔ ∀ i, (e y).1 i ≠ 0 := by
    rw [j.mem_range_analytic_pt, ← hE y hy, hj, Set.mem_compl_iff, not_not]
  have him (q) (hq : q ∈ normalLocus e) : e.symm q ∈ Set.range j.pt := by
    rw [hr _ (e.map_target hq.1), e.right_inv hq.1]
    exact hq.2
  -- The diagonal supplies a point in the complement, also for an empty normal family.
  let line (z : ℂ) : (Fin n → ℂ) × Cn d := (fun _ => z, (e x).2)
  have hline : Continuous line := (continuous_pi fun _ => continuous_id).prodMk continuous_const
  have hl : line 0 = e x := Prod.ext hz.symm rfl
  have hm : ∀ᶠ z in 𝓝 (0 : ℂ), line z ∈ e.target :=
    (hline.tendsto 0).eventually (e.open_target.eventually_mem (hl.symm ▸ e.map_source hx))
  obtain ⟨z,hz',hm'⟩ := ((show ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 from self_mem_nhdsWithin).and
    (hm.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨p,_⟩ := him (line z) ⟨hm',fun _ => hz'⟩
  let : Nonempty O.ratPt := ⟨p⟩
  let ψ := Function.invFun j.pt ∘ e.symm
  have hlift : Set.EqOn (j.pt ∘ ψ) e.symm (normalLocus e) :=
    fun q hq => Function.invFun_eq (him q hq)
  have hjp := j.isOpenEmbedding_pt (Sp.pt (RingHom.id ℂ))
  refine ⟨ψ, hjp.isInducing.continuousOn_iff.mpr ?_, fun _ hq => hlift hq, ?_, ?_⟩
  · exact (show ContinuousOn e.symm (normalLocus e) from fun _ hq =>
      (e.symm_regAt hq.1).continuousAt.continuousWithinAt).congr hlift
  · intro q hq
    exact (congrArg e (hlift hq)).trans (e.right_inv hq.1)
  · intro y hy
    have hq : e (j.pt y) ∈ normalLocus e := ⟨e.map_source hy, (hr _ hy).mp ⟨y,rfl⟩⟩
    exact ⟨hq, hjp.injective ((hlift hq).trans (e.left_inv hy))⟩
/-- Keep the tangential motion of a holomorphic germ while varying all
normal parameters independently in punctured discs of a common radius. -/
theorem snc_slice (j : O ⟶ Y) [IsOpenImmersion j.hom] (hj : E = (Set.range j.hom)ᶜ)
    {r : ℂ → Y.ratPt} (hr : HolAt r 0)
    (e : AChart Y.ratPt ((Fin n → ℂ) × Cn d)) (hx : r 0 ∈ e.source) (hz : (e (r 0)).1 = 0)
    (hE : ∀ y ∈ e.source, y.val.support ∉ E ↔ ∀ i, (e y).1 i ≠ 0) :
    ∃ (R : ℝ) (χ : ℂ × (Fin n → ℂ) → O.ratPt), 0 < R ∧ ContinuousOn χ (domain n R) ∧
      ∀ q ∈ domain n R, j.pt (χ q) = e.symm (q.2, (e (r q.1)).2) ∧
        e (j.pt (χ q)) = (q.2, (e (r q.1)).2) := by
  obtain ⟨ψ,hψ,hl,hi,_⟩ := punctured_inverse j hj (r 0) e hx hz hE
  let v : ℂ × (Fin n → ℂ) → (Fin n → ℂ) × Cn d := fun q => (q.2, (e (r q.1)).2)
  have htang : HolAt (fun z => (e (r z)).2) (Prod.fst (0 : ℂ × (Fin n → ℂ))) :=
    ((e.regAt hx).comp hr).snd
  have hv : HolAt v 0 := regAt_snd.prodMk (htang.comp regAt_fst)
  have hv0 : v 0 = e (r 0) := Prod.ext hz.symm rfl
  have ht : v 0 ∈ e.target := hv0.symm ▸ e.map_source hx
  have good := hv.eventually.and (hv.continuousAt.tendsto.eventually (e.open_target.eventually_mem ht))
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp good
  have hd : domain n R ⊆ ball (0 : ℂ × (Fin n → ℂ)) R := by
    intro q hq
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨hq.1, (pi_norm_lt_iff (x := q.2) hR).mpr fun i => (hq.2 i).2⟩
  have hv' : ContinuousOn v (domain n R) :=
    fun _ hq => (hsub (hd hq)).1.continuousAt.continuousWithinAt
  have hm : Set.MapsTo v (domain n R) (normalLocus e) :=
    fun _ hq => ⟨(hsub (hd hq)).2, fun i => (hq.2 i).1⟩
  exact ⟨R, ψ ∘ v, hR, hψ.comp hv' hm, fun q hq => ⟨hl _ (hm hq), hi _ (hm hq)⟩⟩
/-- With a chosen ordering of all active branches, the raw equations recover
arbitrary normal coordinates on the polydisc. On the punctured germ the
parameters belong to the polydisc and the inverse recovers the projection. -/
theorem snc_chart_of_equiv (b : Arc μ E) (j : O ⟶ Y) [IsOpenImmersion j.hom]
    (hj : E = (Set.range j.hom)ᶜ) (hs : Y.π.SNCAt b.center I)
    (hE : ∀ y, y ∈ E ↔ ∃ i, y ∈ (I i).support)
    (σ : Fin n ≃ Scheme.Hom.active b.center I) :
    ∃ (w : Fin n → Y.X.Raw) (R : ℝ) (χ : ℂ × (Fin n → ℂ) → O.ratPt),
      0 < R ∧ b.Branches I (fun i => b.coord (w i)) ∧
      (∀ i, Y.X.RegAt b.center (w i) ∧ (I (σ i)).stalk b.center = Ideal.span {w i b.center}) ∧
      (∀ i, AnalyticAt ℂ (b.coord (w i)) 0) ∧ (∀ i, b.coord (w i) 0 = 0) ∧
      ContinuousOn χ (domain n R) ∧
      (∀ q ∈ domain n R, ∀ i, (j.pt (χ q)).val.eval (w i) = q.2 i) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), (z, fun i => b.coord (w i) z) ∈ domain n R ∧
        (j.pt (χ (z, fun i => b.coord (w i) z))).val = μ.hom.pt (b.p z) := by
  obtain ⟨r,hr,her⟩ := b.projected_germ
  let x : Y.ratPt := ⟨μ.hom.pt (b.p 0), (μ.pt_over _).trans b.basePoint.self_of_nhds⟩
  have hrx : r 0 = x := Subtype.ext her.self_of_nhds
  obtain ⟨w,d,e,he,hz,hw,heq,hcomp⟩ := snc_coordinates x hs hE σ
  have h0 : r 0 ∈ e.source := hrx.symm ▸ he
  have hz0 : (e (r 0)).1 = 0 := by rw [hrx, hz]
  obtain ⟨R,χ,hR,hχ,hinv⟩ := snc_slice j hj hr e h0 hz0 hcomp
  let τ : Fin n ↪ ι := ⟨fun i => (σ i).val, fun _ _ h => σ.injective (Subtype.ext h)⟩
  refine ⟨w, R, χ, hR, ⟨τ,w,fun i => ⟨(hw i).1, (hw i).2, EventuallyEq.rfl⟩⟩, hw,
    fun i => b.analytic_coord (hw i).1, ?_, hχ, ?_, ?_⟩
  · intro i
    exact (heq x i).symm.trans (congrFun hz i)
  · intro q hq i
    rw [← heq, (hinv q hq).2]
  · have hclosed : IsClosed (μ.hom ⁻¹' E) := by
      rw [hj]
      exact j.hom.isOpenEmbedding.isOpen_range.isClosed_compl.preimage μ.hom.continuous
    have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖(e (r z)).1‖ < R :=
      ((e.regAt h0).comp hr).fst.continuousAt.norm.eventually
        (gt_mem_nhds (by simpa only [Function.comp_apply, hz0, norm_zero] using hR))
    have hrad : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball 0 R := Metric.ball_mem_nhds _ hR
    have hsrc := hr.continuousAt.tendsto.eventually (e.open_source.eventually_mem h0)
    filter_upwards [b.avoids hclosed, her.filter_mono nhdsWithin_le_nhds,
      hsmall.filter_mono nhdsWithin_le_nhds, hrad.filter_mono nhdsWithin_le_nhds,
      hsrc.filter_mono nhdsWithin_le_nhds] with z hout hez hs' hz' hsz
    have hn := (hcomp (r z) hsz).mp (by rw [hez]; exact hout)
    have hcoord : (fun i => b.coord (w i) z) = (e (r z)).1 := by
      funext i
      rw [heq, hez]
      rfl
    rw [hcoord]
    have hdom : (z, (e (r z)).1) ∈ domain n R :=
      ⟨mem_ball_zero_iff.mp hz', fun i => ⟨hn i, (pi_norm_lt_iff (x := (e (r z)).1) hR).mp hs' i⟩⟩
    refine ⟨hdom, ?_⟩
    have hin : j.pt (χ (z, (e (r z)).1)) = e.symm (e (r z)) := (hinv _ hdom).1
    rw [hin, e.left_inv hsz, hez]

/-- The punctured polydisc required for the projected arc, without any
choice of local parameters, order data, or lift as input. -/
theorem exists_snc_chart (b : Arc μ E) (j : O ⟶ Y) [IsOpenImmersion j.hom]
    (hj : E = (Set.range j.hom)ᶜ) (hs : Y.π.SNCAt b.center I)
    (hE : ∀ y, y ∈ E ↔ ∃ i, y ∈ (I i).support) :
    ∃ (n : ℕ) (R : ℝ) (φ : Fin n → ℂ → ℂ) (χ : ℂ × (Fin n → ℂ) → O.ratPt),
      0 < R ∧ b.Branches I φ ∧ (∀ i, AnalyticAt ℂ (φ i) 0) ∧ (∀ i, φ i 0 = 0) ∧
      ContinuousOn χ (domain n R) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), (j.pt (χ (z, fun i => φ i z))).val = μ.hom.pt (b.p z) := by
  let : Finite ι := hs.finite
  obtain ⟨n,⟨σ⟩⟩ := Finite.exists_equiv_fin (Scheme.Hom.active b.center I)
  obtain ⟨w,R,χ,hR,hb,_,ha,hz,hχ,_,hg⟩ := b.snc_chart_of_equiv j hj hs hE σ.symm
  exact ⟨n,R,fun i => b.coord (w i),χ,hR,hb,ha,hz,hχ,hg.mono fun _ h => h.2⟩

#print axioms projected_germ
#print axioms snc_coordinates
#print axioms punctured_inverse
#print axioms snc_slice
#print axioms snc_chart_of_equiv
#print axioms exists_snc_chart
end
end Positive.OrderComparison.Arc
