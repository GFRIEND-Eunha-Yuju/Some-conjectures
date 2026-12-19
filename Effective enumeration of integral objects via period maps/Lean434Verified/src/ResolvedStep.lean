import PuncturedLift
import ArcMonodromy

/-! # A criterion on the open finite cover, before any choice of upstairs model

Only local data on the base are tested. The resolution, its boundary,
its étale point, the transverse arcs, and their punctured lifts are constructed
in the proof. Low-order monodromy and the existence of the initial finite
cover are still geometric hypotheses.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter Topology OAI.NumberTheory.Vojta.Geometry
open Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Resolved
open TransverseOrders OrderComparison BoundaryDetection
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens} {Y O : SchFT ℂ} {j : O ⟶ Y}
    {L G : Type} [Group G] {k : L → ℕ} {T : (c : L) → Fin (k c) → G} {Q : FiniteImage G}
    {ι : Type} [Fintype ι] {I : ι → Y.X.IdealSheafData} {m : ℕ}

/-- Algebraic data on the interior, prior to resolution. -/
structure Diagram (D : Atlas S) (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens) (O : SchFT ℂ) where
  V : SchFT ℂ
  B : SchFT ℂ
  A : SchFT ℂ
  q : V ⟶ N
  i : B ⟶ V
  f : B ⟶ A
  ρ : A ⟶ O
  finite : IsFinite q.hom
  etale : Etale q.hom
  openB : IsOpenImmersion i.hom
  overU : Set.range (i ≫ q ≫ p).hom ⊆ Set.range U.ι
  surj : Surjective f.hom
  action : HasAction D ((i ≫ q ≫ p).hom ≫ a) f.hom
  irred : IrreducibleSpace A.X
  fρ : IsFinite ρ.hom
  eρ : Etale ρ.hom

/-- A torus can be chosen inside any smaller polydisc. -/
private theorem small_torus {n : ℕ} {s : ℝ} (hs : 0 < s) : (domain n s).Nonempty := by
  refine ⟨(0,fun _ => (↑(s/2) : ℂ)),by simpa using hs,fun i => ?_⟩
  have hh := half_pos hs
  refine ⟨Complex.ofReal_ne_zero.mpr hh.ne', ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] using half_lt_self hs

/-- Geometric chart data on the base. The family of germs is tested only on
arcs avoiding the boundary off the centre. No lift to the cover is supplied. -/
def BaseTest {A : SchFT ℂ} (ρ : A ⟶ O) (j : O ⟶ Y) (I : ι → Y.X.IdealSheafData)
    (T : (c : L) → Fin (k c) → G) (Q : FiniteImage G) (m : ℕ) : Prop :=
  ∀ {Z : SchFT ℂ} (μ : Z ⟶ Y) (b : Arc μ (Set.range j.hom)ᶜ),
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), μ.hom (b.p z).support ∈ Set.range j.hom) →
    (∃ σ : Fin m ↪ ι, ∀ i, b.center ∈ (I (σ i)).support) ∨
    ∃ (c : L) (φ : Fin (k c) → ℂ → ℂ) (R : ℝ) (χ : ℂ × (Fin (k c) → ℂ) → O.ratPt),
      0 < R ∧ (∀ i, AnalyticAt ℂ (φ i) 0) ∧ (∀ i, φ i 0 = 0) ∧ b.Branches I φ ∧
      ContinuousOn χ (domain (k c) R) ∧
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), μ.hom.pt (b.p z) = (j.pt (χ (z,fun i => φ i z))).val) ∧
      (∃ v ∈ domain (k c) R, AxisAction ρ.pt (T c) Q (torus χ v)) ∧
      (ArcMonodromy.LongOrbit (T c) φ m ∨ HasShear (localGenerator (T c)) φ)

omit [Fintype ι] in
private theorem mem_small {s : ℝ} (hs : 0 < s) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ punctured s := by
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < s := by
    simpa only [Metric.mem_ball,dist_zero_right] using (Metric.eventually_nhds_iff_ball.mpr
      ⟨s,hs,fun z hz => hz⟩ : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball 0 s)
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with z hz h using ⟨hz,h⟩

/-- Construct the upstairs model and apply the arc criterion. The chart and
the lifted arc need not have the same radius. -/
theorem Diagram.ramified [IsOpenImmersion j.hom] [IsProjective Y.π] [Smooth Y.π]
    [IsIntegral Y.X] (d : Diagram D p a U O) (hdim : 0 < topologicalKrullDim Y.X)
    (hs : Y.π.SNC I) (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    (sep : AvoidsLightWords T m Q) (test : BaseTest d.ρ j I T Q m) :
    RamifiedOpen (D := D) p a U Y (Set.range j.hom)ᶜ m := by
  have := d.fρ
  have := d.eρ
  have := d.irred
  obtain ⟨Z,w,μ,hc,hw,_,hi,_,hp,_,_,hb,hsnc,hz,het⟩ := covering_pair d.ρ j
  let M : BoundaryModel (D := D) p a U Y (Set.range j.hom)ᶜ :=
    ⟨d.V,d.B,d.A,d.A,Z,d.q,d.i,d.f,𝟙 _,w,μ,hi,d.finite,d.etale,d.openB,d.overU,
      d.surj,d.action,by change IsOpenImmersion (𝟙 d.A.X); infer_instance,hw,inferInstance,
      hp,hdim.trans_eq hz.symm,hsnc,het⟩
  apply M.ramified_of_arc_branches hs he sep
  intro b
  have hav : ∀ᶠ z in 𝓝[≠] (0 : ℂ), μ.hom (b.p z).support ∈ Set.range j.hom := by
    simpa only [Set.mem_compl_iff,not_not] using b.avoids hsnc.nc.isClosed
  rcases test μ b hav with h | ⟨c,φ,R,χ,hR,hφ,h0,hbr,hχ,hproj,⟨v,hv,hax⟩,hdet⟩
  · exact .inl h
  obtain ⟨r,l,hr,hl,hll⟩ := b.punctured_lift w hb
  let s := min r R
  have hpos : 0 < s := lt_min hr hR
  have hle : s ≤ R := min_le_right _ _
  have hsub : domain (k c) s ⊆ domain (k c) R := fun u hu =>
    ⟨hu.1.trans_le hle, fun i => ⟨(hu.2 i).1,(hu.2 i).2.trans_le hle⟩⟩
  let P : BoundaryModel.AnalyticTransverse M (k c) := {
    O := O, j := j, ρ := d.ρ, openBase := inferInstance, finite := d.fρ, etale := d.eρ
    square := by change 𝟙 d.A ≫ d.ρ ≫ j = w ≫ μ; rw [Category.id_comp,hc]
    R := s, pos := hpos, φ := φ, analytic := hφ
    center := fun i => by rw [h0 i,norm_zero]; exact hpos
    chart := χ, chart_cont := hχ.mono hsub
    arc := l, arc_cont := hl.mono fun _ h => ⟨h.1,h.2.trans_le (min_le_left _ _)⟩
    projects := by
      filter_upwards [mem_small hr,hproj] with z hz heq
      apply Subtype.ext
      exact (congrArg μ.hom.pt (hll z hz)).trans heq }
  obtain ⟨v',hv'⟩ := small_torus (n := k c) hpos
  have cov : IsCoveringMap (d.ρ.pt : d.A.ratPt → O.ratPt) := d.ρ.finCovering_pt.covering
  exact .inr ⟨c,P,hbr,⟨v',hv',hax.on_torus hχ cov (hsub hv') hv⟩,hdet⟩

#print axioms Diagram.ramified
end
end Positive.Resolved
