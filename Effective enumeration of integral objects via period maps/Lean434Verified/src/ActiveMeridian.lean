import SNCChart
import ActiveBoundary
import ResolvedStep

/-! # Triviality of all low-contact meridians

SNC coordinates produce the punctured chart and the arc projection. The
remaining marking hypothesis identifies the axis actions of the given
algebraic cover. No assumption of nontriviality or large contact order is used.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter Topology OAI.NumberTheory.Vojta.Geometry
open Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active
open TransverseOrders OrderComparison BoundaryDetection Resolved
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens} {Y O : SchFT ℂ} {j : O ⟶ Y}
    {L G : Type} [Group G] {k : L → ℕ} {T : (c : L) → Fin (k c) → G} {Q : FiniteImage G}
    {ι : Type} [Fintype ι] {I : ι → Y.X.IdealSheafData} {m : ℕ}


open scoped ENat
variable {Z A : SchFT ℂ} {μ : Z ⟶ Y} {ρ : A ⟶ O} [IsOpenImmersion j.hom]

/-- A normal polydisc with all branch parameters, moving tangentially with b. -/
structure Slice (j : O ⟶ Y) (I : ι → Y.X.IdealSheafData)
    (b : Arc μ (Set.range j.hom)ᶜ) (n : ℕ) where
  R : ℝ
  φ : Fin n → ℂ → ℂ
  χ : ℂ × (Fin n → ℂ) → O.ratPt
  pos : 0 < R
  analytic : ∀ i, AnalyticAt ℂ (φ i) 0
  zero : ∀ i, φ i 0 = 0
  branches : b.Branches I φ
  cont : ContinuousOn χ (domain n R)
  proj : ∀ᶠ z in 𝓝[≠] (0 : ℂ), μ.hom.pt (b.p z) = (j.pt (χ (z,fun i => φ i z))).val

/-- Pick the analytic coordinates *before* asking about the axis action. -/
def slice (hs : Y.π.SNC I) (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    (b : Arc μ (Set.range j.hom)ᶜ) {n : ℕ} (e : Fin n ≃ Scheme.Hom.active b.center I) :
    Slice j I b n := Classical.choice <| by
  obtain ⟨w,R,χ,hR,hbr,_,ha,h0,hχ,_,hproj⟩ := b.snc_chart_of_equiv j rfl (hs.sncAt _) he e
  exact ⟨R,fun i => b.coord (w i),χ,hR,ha,h0,hbr,hχ,hproj.mono fun _ h => h.2.symm⟩

variable (hs : Y.π.SNC I) (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)

/-- The geometric input on the chosen chart is a label for its coordinate circles. -/
def Marked (ρ : A ⟶ O) (T : (c : L) → Fin (k c) → G) (Q : FiniteImage G)
    (b : Arc μ (Set.range j.hom)ᶜ) (c : L) (e : Fin (k c) ≃ Scheme.Hom.active b.center I) : Prop :=
  let F := slice hs he b e
  ∃ v ∈ domain (k c) F.R, AxisAction ρ.pt (T c) Q (torus F.χ v)

def Markings (ρ : A ⟶ O) (T : (c : L) → Fin (k c) → G) (Q : FiniteImage G) : Prop :=
  ∀ {Z : SchFT ℂ} (μ : Z ⟶ Y) (b : Arc μ (Set.range j.hom)ᶜ),
    ∃ c e, Marked hs he ρ T Q b c e

/-- The word itself is trivial before finite reduction. -/
def Trivial (ρ : A ⟶ O) (T : (c : L) → Fin (k c) → G) (Q : FiniteImage G)
    (b : Arc μ (Set.range j.hom)ᶜ) : Prop :=
  ∃ c e, Marked hs he ρ T Q b c e ∧
    word (T c) (fun i => analyticOrderNatAt ((slice hs he b e).φ i) 0) = 1

/-- A torus can be chosen inside any smaller polydisc. -/
private theorem small_torus {n : ℕ} {s : ℝ} (hs : 0 < s) : (domain n s).Nonempty := by
  refine ⟨(0,fun _ => (↑(s/2) : ℂ)),by simpa using hs,fun i => ?_⟩
  have hh := half_pos hs
  refine ⟨Complex.ofReal_ne_zero.mpr hh.ne', ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] using half_lt_self hs

omit [Fintype ι] in
private theorem mem_small {s : ℝ} (hs : 0 < s) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ punctured s := by
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < s := by
    simpa only [Metric.mem_ball,dist_zero_right] using (Metric.eventually_nhds_iff_ball.mpr
      ⟨s,hs,fun z hz => hz⟩ : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball 0 s)
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with z hz h using ⟨hz,h⟩


include hs he in
/-- Any single-valued lift of the meridian forces the unreduced word to be
trivial at orders below the separation threshold. -/
theorem low_slice
    (M : BoundaryModel (D := D) p a U Y (Set.range j.hom)ᶜ)
    (ρ : M.A ⟶ O) [IsFinite ρ.hom] [Etale ρ.hom]
    (hc : M.v ≫ ρ ≫ j = M.w ≫ M.μ)
    (hb : M.μ.hom ⁻¹' (Set.range j.hom)ᶜ = (Set.range M.w.hom)ᶜ)
    (sep : AvoidsLightWords T m Q)
    (b : Arc M.μ (Set.range j.hom)ᶜ) {t : ℕ}
    (ho : analyticOrderAt b.trace 0 = (t : ℕ∞)) (ht : t < m)
    {c : L} (F : Slice j I b (k c))
    (hh : ∃ v ∈ domain (k c) F.R, AxisAction ρ.pt (T c) Q (torus F.χ v)) :
    word (T c) (fun i => analyticOrderNatAt (F.φ i) 0) = 1 := by
  obtain ⟨v,hv,hax⟩ := hh
  have := M.openZ
  have := M.overlap
  obtain ⟨r,l,hr,hl,hll⟩ := b.punctured_lift M.w hb
  let s := min r F.R
  have hpos : 0 < s := lt_min hr F.pos
  have hle : s ≤ F.R := min_le_right _ _
  have hsub : domain (k c) s ⊆ domain (k c) F.R := fun u hu =>
    ⟨hu.1.trans_le hle, fun i => ⟨(hu.2 i).1,(hu.2 i).2.trans_le hle⟩⟩
  let P : BoundaryModel.AnalyticTransverse M (k c) := {
    O := O, j := j, ρ := ρ, openBase := inferInstance, finite := inferInstance, etale := inferInstance
    square := hc
    R := s, pos := hpos, φ := F.φ, analytic := F.analytic
    center := fun i => by rw [F.zero i,norm_zero]; exact hpos
    chart := F.χ, chart_cont := F.cont.mono hsub
    arc := l, arc_cont := hl.mono fun _ h => ⟨h.1,h.2.trans_le (min_le_left _ _)⟩
    projects := by
      filter_upwards [mem_small hr,F.proj] with z hz heq
      apply Subtype.ext
      exact (congrArg M.μ.hom.pt (hll z hz)).trans heq }
  obtain ⟨v',hv'⟩ := small_torus (n := k c) hpos
  have cov : IsCoveringMap (ρ.pt : M.A.ratPt → O.ratPt) := ρ.finCovering_pt.covering
  have hlab : P.Labels (c := c) T Q := ⟨v',hv',hax.on_torus F.cont cov (hsub hv') hv⟩
  have hp := (b.order_of_branches hs he F.branches F.analytic).trans ho.le
  obtain ⟨path,hw⟩ := P.exists_path hp hlab
  by_contra hn
  exact ht.not_ge (sep.depth (path.fixedWord (hw ▸ hn)))

theorem low_at
    (M : BoundaryModel (D := D) p a U Y (Set.range j.hom)ᶜ)
    (ρ : M.A ⟶ O) [IsFinite ρ.hom] [Etale ρ.hom]
    (hc : M.v ≫ ρ ≫ j = M.w ≫ M.μ)
    (hb : M.μ.hom ⁻¹' (Set.range j.hom)ᶜ = (Set.range M.w.hom)ᶜ)
    (sep : AvoidsLightWords T m Q)
    (b : Arc M.μ (Set.range j.hom)ᶜ) {t : ℕ}
    (ho : analyticOrderAt b.trace 0 = (t : ℕ∞)) (ht : t < m)
    {c : L} {e : Fin (k c) ≃ Scheme.Hom.active b.center I} (hm : Marked hs he ρ T Q b c e) :
    word (T c) (fun i => analyticOrderNatAt ((slice hs he b e).φ i) 0) = 1 := by
  exact low_slice hs he M ρ hc hb sep b ho ht (c := c) (slice hs he b e) hm

theorem low_trivial
    (M : BoundaryModel (D := D) p a U Y (Set.range j.hom)ᶜ)
    (ρ : M.A ⟶ O) [IsFinite ρ.hom] [Etale ρ.hom]
    (hc : M.v ≫ ρ ≫ j = M.w ≫ M.μ)
    (hb : M.μ.hom ⁻¹' (Set.range j.hom)ᶜ = (Set.range M.w.hom)ᶜ)
    (sep : AvoidsLightWords T m Q) (labels : Markings hs he ρ T Q)
    (b : Arc M.μ (Set.range j.hom)ᶜ) {t : ℕ}
    (ho : analyticOrderAt b.trace 0 = (t : ℕ∞)) (ht : t < m) : Trivial hs he ρ T Q b := by
  obtain ⟨c,e,hm⟩ := labels _ b
  exact ⟨c,e,hm,low_at hs he M ρ hc hb sep b ho ht hm⟩

#print axioms low_at
#print axioms slice
#print axioms low_trivial
end
end Positive.Active
