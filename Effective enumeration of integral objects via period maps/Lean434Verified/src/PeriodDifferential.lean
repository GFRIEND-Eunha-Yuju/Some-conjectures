import HodgeAdapter

/-!
# The rank step of §4.2 on one complex chart

`Positive.immersion_exists` supplies one point on each nonempty open subset.
We identify the resulting dense open locus by numerical differential rank,
then compare the graph coordinates of an actual positive lift with the
filtration on its centralizer.
-/

noncomputable section
open Filter Topology Module
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge.HodgeGrading Positive.HodgeAdapter

namespace Positive.PeriodDifferential

variable {E W V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

section Rank

variable [FiniteDimensional ℂ E] {s : Set E} {g : E → W}

/-- Complex dimension of the image of the differential in flat coordinates. -/
def diffRank (g : E → W) (x : E) : ℕ :=
  finrank ℂ (LinearMap.range (fderiv ℂ g x).toLinearMap)

theorem full_rank_iff {x : E} :
    diffRank g x = finrank ℂ E ↔ Function.Injective (fderiv ℂ g x) := by
  let L := (fderiv ℂ g x).toLinearMap
  change finrank ℂ (LinearMap.range L) = finrank ℂ E ↔ Function.Injective L
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have h := L.finrank_range_add_finrank_ker
  omega

theorem isOpen_full_rank (ho : IsOpen s) (hg : ∀ x ∈ s, ContDiffAt ℂ 1 g x) :
    IsOpen {x | x ∈ s ∧ diffRank g x = finrank ℂ E} := by
  rw [isOpen_iff_eventually]
  rintro x ⟨hx, hr⟩
  have hd := (hg x hx).continuousAt_fderiv one_ne_zero
  have hi : ∀ᶠ y in 𝓝 x, Function.Injective (fderiv ℂ g y) :=
    hd.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds (full_rank_iff.mp hr))
  exact ((ho.eventually_mem hx).and hi).mono fun _ h ↦ ⟨h.1, full_rank_iff.mpr h.2⟩

variable [FiniteDimensional ℂ W]

/-- For a complex `C¹` map with locally discrete fibres, full column rank holds on
an open subset dense in the given open domain, of arbitrary finite dimension. -/
theorem full_rank_open_dense (ho : IsOpen s) (hg : ∀ x ∈ s, ContDiffAt ℂ 1 g x)
    (hi : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, g y = g x → y = x) :
    IsOpen {x | x ∈ s ∧ diffRank g x = finrank ℂ E} ∧
      s ⊆ closure {x | x ∈ s ∧ diffRank g x = finrank ℂ E} := by
  refine ⟨isOpen_full_rank ho hg, fun x hx ↦ mem_closure_iff_frequently.mpr ?_⟩
  intro hn
  obtain ⟨t, ht, ot, xt⟩ := mem_nhds_iff.mp ((ho.eventually_mem hx).and hn)
  obtain ⟨z, hz, hd⟩ := immersion_exists (f := g) ot ⟨x, xt⟩
    (fun y hy ↦ hg y (ht hy).1) (fun y hy ↦ hi y (ht hy).1)
  exact (ht hz).2 ⟨(ht hz).1, full_rank_iff.mpr hd⟩

/-- In particular the discrete-fibre hypothesis is only needed on a dense open
part `t` of the chart, as for the isomorphism locus of a modification. -/
theorem analytic_full_rank_open_dense {t : Set E} (ho : IsOpen s) (ot : IsOpen t)
    (ht : t ⊆ s) (hd : s ⊆ closure t) (hg : ∀ x ∈ s, AnalyticAt ℂ g x)
    (hi : ∀ x ∈ t, ∀ᶠ y in 𝓝 x, g y = g x → y = x) :
    IsOpen {x | x ∈ s ∧ diffRank g x = finrank ℂ E} ∧
      s ⊆ closure {x | x ∈ s ∧ diffRank g x = finrank ℂ E} := by
  refine ⟨isOpen_full_rank ho fun x hx ↦ (hg x hx).contDiffAt, hd.trans ?_⟩
  have h := full_rank_open_dense ot (fun x hx ↦ (hg x (ht hx)).contDiffAt) hi
  exact closure_minimal (h.2.trans (closure_mono fun _ hx ↦ ⟨ht hx.1, hx.2⟩)) isClosed_closure

end Rank

section FlagChart

variable {M : Model V} {F : E → Flag M} {B : Flag M} {x : E}

/-- The upstream section test is exactly the kernel of the chart differential. -/
theorem chart_ker (h : Horizontal (fun y ↦ (F y).fil) x) (hx : F x ∈ B.hood) :
    LinearMap.ker (fderiv ℂ (fun y ↦ B.chart (F y)) x).toLinearMap =
      invisible (fun y ↦ (F y).fil) x := by
  ext u
  exact (h.invisible_iff hx u).symm

end FlagChart

section Graph

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]
  {S : E → Submodule ℂ C} {a : E}

/-- Normalize analytic projectors to have the fixed kernel of the projector at `a`.
This removes the derivative due to a varying choice of complementary space. -/
theorem graph_projectors {R : E → C →L[ℂ] C} (ha : AnalyticAt ℂ R a)
    (hr : ∀ᶠ y in 𝓝 a, LinearMap.IsProj (S y) (R y)) :
    ∃ Q : E → C →L[ℂ] C, ∀ᶠ x in 𝓝 a, AnalyticAt ℂ Q x ∧
      LinearMap.IsProj (S x) (Q x) ∧ ∀ y v, Q y (Q x v) = Q y v := by
  let P := R a
  have hp (v : C) : P (P v) = P v := hr.self_of_nhds.map_id _ (hr.self_of_nhds.map_mem _)
  let A := fun y ↦ P * R y + (1 - P) * (1 - R y)
  have hA : AnalyticAt ℂ A a :=
    (analyticAt_const.mul ha).add (analyticAt_const.mul (analyticAt_const.sub ha))
  have he : A a = 1 := by
    change P * P + (1 - P) * (1 - P) = 1
    ext v
    simp only [mul_apply_eq_comp, add_apply, sub_apply, one_apply_eq_self, map_sub, hp]
    abel
  let Q := fun y ↦ Ring.inverse (A y) * P
  have hQ : AnalyticAt ℂ Q a := ((analyticAt_inverse 1).comp_of_eq hA he).mul analyticAt_const
  have hu : ∀ᶠ y in 𝓝 a, IsUnit (A y) := hA.continuousAt (Units.isOpen.mem_nhds (by simp [he]))
  have hm : ∀ᶠ y in 𝓝 a, LinearMap.IsProj (S y) (Q y) ∧ ∀ v, P (Q y v) = P v := by
    filter_upwards [hr, hu] with y hy hunit
    have hleft : Function.LeftInverse (Ring.inverse (A y) : C →L[ℂ] C) (A y) :=
      fun v ↦ DFunLike.congr_fun (Ring.inverse_mul_cancel _ hunit) v
    have hq (v : C) : A y (Q y v) = P v := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hunit) (P v)
    have hfix (v : C) (hv : v ∈ S y) : A y v = P v := by
      simp only [A, add_apply, mul_apply_eq_comp, sub_apply, one_apply_eq_self, hy.map_id _ hv,
        sub_self, map_zero, add_zero]
    have hpr (v : C) : P (A y v) = P (R y v) := by
      simp only [A, add_apply, mul_apply_eq_comp, sub_apply, one_apply_eq_self, map_sub,
        map_add, hp, sub_self, add_zero]
    have hmem (v : C) : Q y v ∈ S y := by
      have h : R y (Q y v) = Q y v := by
        apply hleft.injective
        rw [hfix _ (hy.map_mem _), ← hpr, hq, hp]
      exact h ▸ hy.map_mem (Q y v)
    exact ⟨⟨hmem, fun v hv ↦ hleft.injective ((hq v).trans (hfix v hv).symm)⟩,
      fun v ↦ (hfix _ (hmem v)).symm.trans (hq v)⟩
  refine ⟨Q, ?_⟩
  filter_upwards [hQ.eventually_analyticAt, hm] with x hx h
  exact ⟨hx, h.1, fun y v ↦ congrArg (Ring.inverse (A y) : C →L[ℂ] C) (h.2 v)⟩

variable {x u : E} {Q : E → C →L[ℂ] C}

omit [FiniteDimensional ℂ C] in
/-- The differential of a graph projector vanishes precisely when derivatives
of all local sections stay in the moving subspace at the base point. -/
theorem graph_deriv_eq_zero_iff (ha : AnalyticAt ℂ Q x)
    (hp : ∀ᶠ y in 𝓝 x, LinearMap.IsProj (S y) (Q y))
    (hc : ∀ᶠ y in 𝓝 x, ∀ v, Q x (Q y v) = Q x v) :
    fderiv ℂ Q x u = 0 ↔ ∀ t : E → C, AnalyticAt ℂ t x →
      (∀ᶠ y in 𝓝 x, t y ∈ S y) → fderiv ℂ t x u ∈ S x := by
  constructor
  · intro hd t ht hm
    have he : (fun y ↦ Q y (t y)) =ᶠ[𝓝 x] t :=
      (hp.and hm).mono fun _ h ↦ h.1.map_id _ h.2
    have he' := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_clm_apply ha.differentiableAt ht.differentiableAt] at he'
    have h := DFunLike.congr_fun he' u
    change Q x (fderiv ℂ t x u) + (fderiv ℂ Q x u) (t x) = fderiv ℂ t x u at h
    rw [hd, zero_apply, add_zero] at h
    exact h ▸ hp.self_of_nhds.map_mem (fderiv ℂ t x u)
  · intro h
    ext v
    have ht : AnalyticAt ℂ (fun y ↦ Q y v) x :=
      ((ContinuousLinearMap.apply ℂ C v).analyticAt _).comp ha
    have hm := h _ ht (hp.mono fun y hy ↦ hy.map_mem v)
    have he : (fun y ↦ Q x (Q y v)) =ᶠ[𝓝 x] fun _ ↦ Q x v := hc.mono fun _ hy ↦ hy v
    have he' := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_fun_comp x (Q x).differentiableAt ht.differentiableAt,
      (Q x).fderiv, fderiv_fun_const] at he'
    have hz : fderiv ℂ (fun y ↦ Q y v) x u = 0 :=
      (hp.self_of_nhds.map_id _ hm).symm.trans (DFunLike.congr_fun he' u)
    rw [fderiv_clm_apply ha.differentiableAt (differentiableAt_const v)] at hz
    simpa using hz

end Graph

section Central

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]
  {M : Model V} {H : Set (V →ₗ[ℂ] V)} (e : C ≃ₗ[ℂ] commutant H)
  {F : E → Flag M} {x u : E}
  (hH : ∀ y, ∀ g ∈ H, ∀ p v, v ∈ (grading (F y)).piece p → g v ∈ (grading (F y)).piece p)

include hH

/-- Only the zeroth step of the centralizer is needed to test the original
infinitesimal period map. Extend a commuting projector at `x` as a section of
this step. Acting on any section of the original flag preserves its value at
`x` and gives a new section whose derivative stays in that step. -/
theorem zeroStep_invisible_iff (h : Horizontal (fun y ↦ (F y).fil) x) :
    (∀ T : E → C, AnalyticAt ℂ T x → (∀ᶠ y in 𝓝 x, T y ∈ centralFil e (F y).fil 0) →
      fderiv ℂ T x u ∈ centralFil e (F x).fil 0) ↔ u ∈ invisible (fun y ↦ (F y).fil) x := by
  constructor
  · intro ht p s hs
    obtain ⟨P, hc, hp⟩ := (grading (F x)).step_projection (hH x) p
    rw [grading_step] at hp
    obtain ⟨w, hw⟩ := e.surjective ⟨P, hc⟩
    have hw' : w ∈ centralFil e (F x).fil 0 := by
      intro q v hv
      change (e w).val v ∈ (F x).fil (q + 0)
      rw [hw, add_zero]
      change P v ∈ (F x).fil q
      rcases le_total q p with hq | hq
      · exact (F x).pos.anti hq (hp.map_mem v)
      · rw [hp.map_id v ((F x).pos.anti hq hv)]
        exact hv
    obtain ⟨T, hT, hx, _⟩ := (central_horizontal e hH h).lift 0 w hw'
    let B : C →L[ℂ] V →L[ℂ] V := LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp ((commutant H).subtype.comp e.toLinearMap))
    have hP (v : V) : B (T x) v = P v := by
      change (e (T x)).val v = P v
      rw [hx, hw]
    let t := fun y ↦ (B ∘ T) y (s y)
    have hsec : IsSection (fun y ↦ (F y).fil) x p t := by
      refine ⟨(B.analyticAt_bilinear _).comp (hT.hol.prod hs.hol), ?_⟩
      filter_upwards [hT.mem, hs.mem] with y hy hy'
      exact (add_zero p) ▸ (hy p (s y) hy')
    have he : t x = s x := (hP _).trans (hp.map_id _ hs.mem.self_of_nhds)
    have hd : fderiv ℂ t x u ∈ (F x).fil p := by
      have hdT := ht T hT.hol hT.mem p _ hs.mem.self_of_nhds
      change B (fderiv ℂ T x u) (s x) ∈ (F x).fil (p + 0) at hdT
      rw [add_zero] at hdT
      have hd := ((B.hasFDerivAt.comp x hT.hol.differentiableAt.hasFDerivAt).clm_apply
        hs.hol.differentiableAt.hasFDerivAt).fderiv
      unfold t
      rw [hd]
      change B (T x) (fderiv ℂ s x u) + B (fderiv ℂ T x u) (s x) ∈ _
      rw [hP]
      exact add_mem (hp.map_mem _) hdT
    have heq := h.fderiv_graph_of_section (F x).mem_hood hs u (s x) rfl
    rw [h.fderiv_graph_of_section (F x).mem_hood hsec u _ (by rw [he]),
      Flag.graph_eq (F x).mem_hood hd, sub_self, eq_comm, sub_eq_zero] at heq
    rw [heq]
    exact Flag.graph_mem ..
  · intro hu T ha hm
    rw [← central_invisible e hH h] at hu
    exact hu 0 T ⟨ha, hm⟩

/-- Realize the central period differential in ordinary finite-dimensional
coordinates. `Q` is the graph projection of the zeroth step with a fixed
complement, and its differential has the kernel of the original flag. -/
theorem central_chart {a : E} (hh : ∀ᶠ x in 𝓝 a, Horizontal (fun y ↦ (F y).fil) x) :
    ∃ Q : E → C →L[ℂ] C, ∀ᶠ x in 𝓝 a, AnalyticAt ℂ Q x ∧
      LinearMap.IsProj (centralFil e (F x).fil 0) (Q x) ∧ (∀ y v, Q y (Q x v) = Q y v) ∧
      LinearMap.ker (fderiv ℂ Q x).toLinearMap = invisible (fun y ↦ (F y).fil) x := by
  obtain ⟨R, ha, hr⟩ := central_projections e hH hh.self_of_nhds 0
  obtain ⟨Q, hQ⟩ := graph_projectors (S := fun y ↦ centralFil e (F y).fil 0) ha hr
  refine ⟨Q, ?_⟩
  filter_upwards [hh, hQ, hQ.eventually_nhds] with x hx hq hq'
  refine ⟨hq.1, hq.2.1, hq.2.2, ?_⟩
  ext u
  exact (graph_deriv_eq_zero_iff (S := fun y ↦ centralFil e (F y).fil 0) hq.1
    (hq'.mono fun _ h ↦ h.2.1) (hq'.mono fun _ h ↦ h.2.2 x)).trans
    (zeroStep_invisible_iff e hH hx)

end Central

section Comparison

variable [FiniteDimensional ℂ E] {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C]
  {g : E → W} {q : E → C} {x : E}

theorem rank_eq_of_ker_eq
    (hk : LinearMap.ker (fderiv ℂ g x).toLinearMap = LinearMap.ker (fderiv ℂ q x).toLinearMap) :
    diffRank g x = diffRank q x := by
  have hg := (fderiv ℂ g x).toLinearMap.finrank_range_add_finrank_ker
  rw [hk] at hg
  exact Nat.add_right_cancel (hg.trans
    (fderiv ℂ q x).toLinearMap.finrank_range_add_finrank_ker.symm)

/-- Kernel comparison transports the complete numerical rank statement, including
openness. Only `g` needs any assumptions on the size of its fibres. -/
theorem full_rank_transfer [FiniteDimensional ℂ W] {s t : Set E} (ho : IsOpen s)
    (ot : IsOpen t) (hd : s ⊆ closure (s ∩ t)) (hg : ∀ x ∈ s, AnalyticAt ℂ g x)
    (hi : ∀ x ∈ s ∩ t, ∀ᶠ y in 𝓝 x, g y = g x → y = x)
    (hk : ∀ x ∈ s, LinearMap.ker (fderiv ℂ g x).toLinearMap =
      LinearMap.ker (fderiv ℂ q x).toLinearMap) :
    IsOpen {x | x ∈ s ∧ diffRank q x = finrank ℂ E} ∧
      s ⊆ closure {x | x ∈ s ∧ diffRank q x = finrank ℂ E} := by
  have he : {x | x ∈ s ∧ diffRank g x = finrank ℂ E} =
      {x | x ∈ s ∧ diffRank q x = finrank ℂ E} := by
    ext x
    exact and_congr_right fun hx ↦ by rw [rank_eq_of_ker_eq (hk x hx)]
  rw [← he]
  exact analytic_full_rank_open_dense ho (ho.inter ot) Set.inter_subset_left hd hg hi

end Comparison

section Lifts

variable [FiniteDimensional ℂ E] {M : Model V} {obs : E → Set (Fil V)} {f : E → Fil V}
  {a : E} {U t : Set E} {H : Set (V →ₗ[ℂ] V)}
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]

/-- The local rank argument of §4.2. The observations need discrete fibres only
on the open `t` whose closure contains a neighbourhood of `a`. In a single open
chart `s`, the positive flag coordinates `g` and the centralizer graph `Q` have
equal differential rank at *every* point. Their common full-column-rank locus is
open and dense in `s`. All centralizer data are constructed from the lift. -/
theorem lifts_full_rank_on (e : C ≃ₗ[ℂ] commutant H) (hs : H ⊆ fixing M f U)
    (h : M.Lifts obs f a) (hu : U ∈ 𝓝 a) (ot : IsOpen t) (ht : closure t ∈ 𝓝 a)
    (hi : ∀ᶠ x in 𝓝 a, x ∈ t → ∀ᶠ y in 𝓝 x, obs y = obs x → y = x) :
    let c := fun y ↦ centralFil e (f y)
    ∃ (F : E → Flag M) (Q : E → C →L[ℂ] C) (s : Set E),
      let g := fun y ↦ (F a).chart (F y)
      IsOpen s ∧ a ∈ s ∧ s ⊆ U ∧
      (∀ x ∈ s, f x = (F x).fil ∧ F x ∈ (F a).hood ∧ obs x = M.orbit (f x) ∧
        AnalyticAt ℂ g x ∧ AnalyticAt ℂ Q x ∧ LinearMap.IsProj (c x 0) (Q x) ∧
        (∀ y v, Q y (Q x v) = Q y v) ∧ Horizontal c x ∧
        LinearMap.ker (fderiv ℂ g x).toLinearMap = invisible f x ∧
        LinearMap.ker (fderiv ℂ Q x).toLinearMap = invisible c x ∧
        invisible c x = invisible f x ∧ diffRank g x = diffRank Q x ∧
        diffRank Q x + finrank ℂ (invisible c x) = finrank ℂ E) ∧
      IsOpen {x | x ∈ s ∧ diffRank Q x = finrank ℂ E} ∧
      s ⊆ closure {x | x ∈ s ∧ diffRank Q x = finrank ℂ E} := by
  let c := fun y ↦ centralFil e (f y)
  obtain ⟨F, he, hH⟩ := fixed_flags (h.mono fun _ hy ↦ hy.1) hu hs
  let g := fun y ↦ (F a).chart (F y)
  have hh : ∀ᶠ x in 𝓝 a, Horizontal (fun z ↦ (F z).fil) x :=
    (h.and he.eventuallyEq_nhds).mono fun _ hx ↦ hx.1.2.1.congr hx.2
  have hb : ∀ᶠ x in 𝓝 a, F x ∈ (F a).hood :=
    (Horizontal.continuousAt (F := F) hh.self_of_nhds).eventually (F a).hood_mem_nhds
  obtain ⟨Q, hQ⟩ := central_chart e hH hh
  have hbase : ∀ᶠ x in 𝓝 a, x ∈ U ∧ x ∈ closure t ∧ F x ∈ (F a).hood ∧
      obs x = M.orbit (f x) ∧ (x ∈ t → ∀ᶠ y in 𝓝 x, obs y = obs x → y = x) := by
    filter_upwards [hu, ht, hb, h, hi] with x hx hxt hxb hl hi'
    exact ⟨hx, hxt, hxb, hl.2.2, hi'⟩
  obtain ⟨s, hm, os, ha⟩ := mem_nhds_iff.mp (hbase.and (he.eventuallyEq_nhds.and (hh.and hQ)))
  have hker (x) (hx : x ∈ s) : LinearMap.ker (fderiv ℂ g x).toLinearMap =
      LinearMap.ker (fderiv ℂ Q x).toLinearMap := by
    obtain ⟨h₁, _, h₂, _, _, _, h₃⟩ := hm hx
    exact (chart_ker h₂ h₁.2.2.1).trans h₃.symm
  refine ⟨F, Q, s, os, ha, fun _ hx ↦ (hm hx).1.1, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨_, _, hxB, ho, _⟩, hf, hF, hA, hp, hc, hk⟩ := hm hx
    have hxF : f x = (F x).fil := hf.self_of_nhds
    have hcf : (fun y ↦ centralFil e (F y).fil) =ᶠ[𝓝 x] c := hf.symm.fun_comp (centralFil e)
    have hci : invisible c x = invisible (fun y ↦ (F y).fil) x :=
      (invisible_congr hcf).symm.trans (central_invisible e hH hF)
    have hk' := hk.trans hci.symm
    refine ⟨hxF, hxB, ho, hF.analyticAt_chart hxB, hA, ?_, hc,
      (central_horizontal e hH hF).congr hcf, (chart_ker hF hxB).trans (invisible_congr hf).symm,
      hk', hci.trans (invisible_congr hf).symm, rank_eq_of_ker_eq (hker x hx), ?_⟩
    · change LinearMap.IsProj (centralFil e (f x) 0) (Q x)
      rw [hxF]
      exact hp
    · rw [← hk']
      exact (fderiv ℂ Q x).toLinearMap.finrank_range_add_finrank_ker
  · refine full_rank_transfer (g := g) os ot ?_ ?_ ?_ hker
    · intro x hx
      have hf := mem_closure_iff_frequently.mp (show x ∈ closure t from (hm hx).1.2.1)
      exact mem_closure_iff_frequently.mpr ((hf.and_eventually (os.eventually_mem hx)).mono
        fun _ hy ↦ ⟨hy.2, hy.1⟩)
    · exact fun _ hx ↦ (hm hx).2.2.1.analyticAt_chart (hm hx).1.2.2.1
    · rintro x ⟨hx, hxt⟩
      obtain ⟨⟨_, _, bx, ox, ix⟩, ex, _⟩ := hm hx
      filter_upwards [os.eventually_mem hx, ix hxt] with y hy iy
      intro heq
      obtain ⟨⟨_, _, by', oy, _⟩, ey, _⟩ := hm hy
      have hxy := (F a).chart_injOn by' bx heq
      have ey' : f y = (F y).fil := ey.self_of_nhds
      have ex' : f x = (F x).fil := ex.self_of_nhds
      apply iy
      rw [oy, ox, ey', ex', hxy]

/-- With exactly the inputs of `HodgeAdapter.lifts_central_immersion`, use the
canonical normed centralizer of all marking changes fixing this local lift.
The common immersion locus is open and dense on an open neighbourhood of `a`.
Its cutout is given by full rank of an explicit analytic projector family. -/
theorem lifts_full_rank (h : M.Lifts obs f a) (hu : U ∈ 𝓝 a)
    (hi : ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, obs y = obs x → y = x) :
    let D := normedCommutant (fixing M f U)
    letI : NormedAddCommGroup ↥D := inferInstance
    letI : NormedSpace ℂ ↥D := inferInstance
    let c := fun y ↦ centralFil (C := ↥D) (H := fixing M f U) (toCommutant (fixing M f U)) (f y)
    ∃ (Q : E → Op ↥D) (s : Set E), IsOpen s ∧ a ∈ s ∧ s ⊆ U ∧
      (∀ x ∈ s, Horizontal c x ∧ invisible c x = invisible f x ∧
        AnalyticAt ℂ Q x ∧ LinearMap.IsProj (c x 0) (Q x) ∧
        LinearMap.ker (fderiv ℂ Q x).toLinearMap = invisible c x ∧
        (diffRank Q x = finrank ℂ E ↔ invisible c x = ⊥)) ∧
      IsOpen {x | x ∈ s ∧ invisible c x = ⊥} ∧ s ⊆ closure {x | x ∈ s ∧ invisible c x = ⊥} := by
  let D := normedCommutant (fixing M f U)
  let _ : NormedAddCommGroup ↥D := inferInstance
  let _ : NormedSpace ℂ ↥D := inferInstance
  let e : ↥D ≃ₗ[ℂ] commutant (fixing M f U) := toCommutant (fixing M f U)
  let c := fun y ↦ centralFil (C := ↥D) e (f y)
  obtain ⟨_, Q, s, os, ha, hs, hp, hd⟩ := lifts_full_rank_on (C := ↥D) e (Set.Subset.refl _)
    h hu isOpen_univ (by simp) (hi.mono fun _ hx _ ↦ hx)
  have he (x) (hx : x ∈ s) : diffRank Q x = finrank ℂ E ↔ invisible c x = ⊥ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hk, _⟩ := hp x hx
    rw [← hk, LinearMap.ker_eq_bot]
    exact full_rank_iff
  have he' : {x | x ∈ s ∧ diffRank Q x = finrank ℂ E} =
      {x | x ∈ s ∧ invisible c x = ⊥} := by
    ext x
    exact and_congr_right (he x)
  rw [he'] at hd
  refine ⟨Q, s, os, ha, hs, fun x hx ↦ ?_, hd⟩
  obtain ⟨_, _, _, _, hq, hproj, _, hh, _, hk, hi', _⟩ := hp x hx
  exact ⟨hh, hi', hq, hproj, hk, he x hx⟩

end Lifts

end Positive.PeriodDifferential
end
