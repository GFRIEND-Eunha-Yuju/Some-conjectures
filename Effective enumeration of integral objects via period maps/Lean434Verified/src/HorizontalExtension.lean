import HorizontalDescent
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Horizontal extension through a singular chart (§4.1)

In an ambient complex chart the pullback of a resolution is the analytic relation
`π r = τ y`. We construct local holomorphic sections over a dense open of the test
chart from coverage of the test chart. The sections must satisfy the relation as
*germs*. A regular point of the projection on the ambient product would not suffice.

The slicing argument below is adapted from the strategy of OAI's
`NumberTheory.Transcendence.Shared.AnalyticSard`. Here the induction conclusion
keeps an additional analytic equation on the entire section. This allows a singular
fibre product without assuming a resolution of that product or generic smoothness.
-/

noncomputable section
open Filter Topology TopologicalSpace Set Function Module
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive.HorizontalDescent

namespace Positive.HorizontalExtension

variable {W E A : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- A section centred at a point of `k`, satisfying the analytic constraint `g = 0`.
The germ need not stay in `k`. The compact set serves only to select its centre. -/
def SectionThrough (p : W → E) (g : W → A) (k : Set W) : Prop :=
  ∃ x ∈ k, ∃ σ : E → W, AnalyticAt ℂ σ (p x) ∧ σ (p x) = x ∧
    p ∘ σ =ᶠ[𝓝 (p x)] id ∧ g ∘ σ =ᶠ[𝓝 (p x)] 0

theorem surjective_of_section {p : W → E} {x : W} {σ : E → W}
    (hp : AnalyticAt ℂ p x) (hσ : AnalyticAt ℂ σ (p x)) (hx : σ (p x) = x)
    (he : p ∘ σ =ᶠ[𝓝 (p x)] id) : Surjective (fderiv ℂ p x) := by
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (hx.symm ▸ hp.differentiableAt) hσ.differentiableAt, hx, fderiv_id] at hd
  exact fun v ↦ ⟨fderiv ℂ σ (p x) v, DFunLike.congr_fun hd v⟩

private def Selection (n : ℕ) : Prop :=
  ∀ {W E A : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ E] [FiniteDimensional ℂ A],
    finrank ℂ W = n → ∀ {k : Set W} {p : W → E} {g : W → A},
    IsCompact k → AnalyticOnNhd ℂ p k → AnalyticOnNhd ℂ g k →
    (∀ x ∈ k, g x = 0) → (interior (p '' k)).Nonempty → SectionThrough p g k

section Selection

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ E] [FiniteDimensional ℂ A]
  {p : W → E} {g : W → A} {k : Set W}

/-- Discard the union of the relatively open pieces whose images are meagre. -/
private def LargeAtEveryPoint (p : W → E) (s : Set W) : Prop :=
  ∀ x ∈ s, ∀ U ∈ 𝓝 x, ∃ t ⊆ s, t ⊆ U ∧ IsCompact t ∧ (interior (p '' t)).Nonempty

private theorem large_piece (hk : IsCompact k) (hp : ContinuousOn p k)
    (hi : (interior (p '' k)).Nonempty) :
    ∃ s ⊆ k, s.Nonempty ∧ LargeAtEveryPoint p s := by
  let I := {u : Set W // IsOpen u ∧ IsMeagre (p '' (k ∩ u))}
  let bad := ⋃ i : I, i.val
  have ho : IsOpen bad := isOpen_iUnion fun i ↦ i.property.1
  have hm : IsMeagre (p '' (k ∩ bad)) := by
    obtain ⟨u, hu, he⟩ := isOpen_iUnion_countable (fun i : I ↦ i.val) fun i ↦ i.property.1
    rw [show bad = _ from he.symm]
    simp_rw [inter_iUnion, image_iUnion]
    exact isMeagre_biUnion hu fun i _ ↦ i.property.2
  refine ⟨k \ bad, sdiff_subset, ?_, ?_⟩
  · by_contra hn
    have hs : k ⊆ bad := fun _ hx ↦ by_contra fun h ↦ hn ⟨_, hx, h⟩
    rw [inter_eq_self_of_subset_left hs] at hm
    exact not_isMeagre_of_isOpen isOpen_interior hi (hm.mono interior_subset)
  intro x hx U hU
  obtain ⟨V, hv, hclosed, hsub⟩ := exists_mem_nhds_isClosed_subset hU
  have hc := (hk.diff ho).inter_right hclosed
  refine ⟨_, inter_subset_left, inter_subset_right.trans hsub, hc, ?_⟩
  by_contra hn
  have hci := (hc.image_of_continuousOn (hp.mono (inter_subset_left.trans sdiff_subset))).isClosed
  have small := (hci.isNowhereDense_iff.mpr (not_nonempty_iff_eq_empty.mp hn)).isMeagre
  have hv' : IsMeagre (p '' (k ∩ interior V)) := by
    refine (hm.union small).mono ?_
    rw [← image_union]
    apply image_mono
    intro y hy
    by_cases h : y ∈ bad
    · exact .inl ⟨hy.1, h⟩
    · exact .inr ⟨⟨hy.1, h⟩, interior_subset hy.2⟩
  exact hx.2 (mem_iUnion.mpr ⟨⟨_, isOpen_interior, hv'⟩, mem_interior_iff_mem_nhds.mpr hv⟩)

private theorem split_scalar (L : W →L[ℂ] ℂ) (hs : Surjective L) :
    ∃ e : W ≃L[ℂ] ℂ × LinearMap.ker L.toLinearMap, ∀ w, (e w).1 = L w := by
  let K := LinearMap.ker L.toLinearMap
  obtain ⟨P, hP⟩ := LinearMap.exists_extend (LinearMap.id (R := ℂ) (M := K))
  let J := L.toLinearMap.prod P
  have hi : Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let u : K := ⟨x, congrArg Prod.fst hx⟩
    have hu : u = 0 := (LinearMap.congr_fun hP u).symm.trans (congrArg Prod.snd hx)
    exact congrArg Subtype.val hu
  have he : finrank ℂ W = finrank ℂ (ℂ × K) := by
    have h := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h
    rw [finrank_prod]
    exact h.symm
  exact ⟨(LinearEquiv.ofBijective J ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩).toContinuousLinearEquiv,
    fun _ ↦ rfl⟩

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
/-- Take a small compact piece in coordinates with first coordinate `h`. -/
private theorem cut_chart (hk : LargeAtEveryPoint p k) {x : W} (hx : x ∈ k) {h : W → ℂ}
    (ha : AnalyticAt ℂ h x) (hs : Surjective (fderiv ℂ h x)) :
    let K := LinearMap.ker (fderiv ℂ h x).toLinearMap
    finrank ℂ K < finrank ℂ W ∧ ∃ (e : OpenPartialHomeomorph W (ℂ × K)) (t : Set (ℂ × K)),
      IsCompact t ∧ (interior ((p ∘ e.symm) '' t)).Nonempty ∧ (∀ z, (e z).1 = h z) ∧
      ∀ z ∈ t, z ∈ e.target ∧ e.symm z ∈ k ∧ AnalyticAt ℂ e.symm z := by
  let K := LinearMap.ker (fderiv ℂ h x).toLinearMap
  obtain ⟨J, hJ⟩ := split_scalar _ hs
  have hd := J.toLinearEquiv.finrank_eq
  rw [finrank_prod, finrank_self] at hd
  refine ⟨by omega, ?_⟩
  let P := (ContinuousLinearMap.snd ℂ ℂ K).comp J.toContinuousLinearMap
  let H := fun w ↦ (h w, P w)
  have hH : AnalyticAt ℂ H x := ha.prod (P.analyticAt _)
  have hD : fderiv ℂ H x = J.toContinuousLinearMap := by
    rw [(ha.differentiableAt.hasFDerivAt.prodMk P.hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun w ↦ Prod.ext (hJ w).symm rfl
  have hS : HasStrictFDerivAt H J.toContinuousLinearMap x := hD ▸ hH.hasStrictFDerivAt
  let e := hS.toOpenPartialHomeomorph H
  have hx' : x ∈ e.source := hS.mem_toOpenPartialHomeomorph_source
  have hI := e.analyticAt_symm' (i := J) hx' hH hD
  obtain ⟨t, ht, he, hc, hi⟩ := hk x hx _ ((e.open_source.eventually_mem hx').and
    ((e.continuousAt hx').eventually hI.eventually_analyticAt))
  have hsub : t ⊆ e.source := fun _ hw ↦ (he hw).1
  refine ⟨e, e '' t, hc.image_of_continuousOn (e.continuousOn.mono hsub),
    hi.mono (interior_mono ?_), fun _ ↦ rfl, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨e w, mem_image_of_mem e hw, by rw [comp_apply, e.left_inv (hsub hw)]⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨e.map_source (hsub hw), (e.left_inv (hsub hw)).symm ▸ ht hw, (he hw).2⟩

/-- When an equation cutting the large piece is regular, solve on its zero slice.
The extra equation `g` passes to the induction hypothesis by restriction. -/
private theorem solve_on_cut (ih : ∀ n < finrank ℂ W, Selection n)
    (hk : LargeAtEveryPoint p k) (hp : AnalyticOnNhd ℂ p k) (hg : AnalyticOnNhd ℂ g k)
    (hz : ∀ x ∈ k, g x = 0) {h : W → ℂ} (he : ∀ w ∈ k, h w = 0)
    {x : W} (hx : x ∈ k) (ha : AnalyticAt ℂ h x) (hs : Surjective (fderiv ℂ h x)) :
    SectionThrough p g k := by
  let K := LinearMap.ker (fderiv ℂ h x).toLinearMap
  obtain ⟨hd, e, t, ht, hi, hcoord, hloc⟩ := cut_chart hk hx ha hs
  let l : K → W := fun v ↦ e.symm (0, v)
  have hfst (z) (hzt : z ∈ t) : z.1 = 0 := by
    rw [← e.right_inv (hloc z hzt).1, hcoord, he _ (hloc z hzt).2.1]
  have hl (v) (hv : v ∈ Prod.snd '' t) : l v ∈ k ∧ AnalyticAt ℂ l v := by
    obtain ⟨⟨a, v⟩, ht', rfl⟩ := hv
    have h0 : a = 0 := hfst _ ht'
    subst a
    exact ⟨(hloc _ ht').2.1, (hloc _ ht').2.2.comp (analyticAt_const.prod analyticAt_id)⟩
  have hi' : (interior ((p ∘ l) '' (Prod.snd '' t))).Nonempty := by
    apply hi.mono (interior_mono ?_)
    rintro _ ⟨⟨a, v⟩, hv, rfl⟩
    have h0 : a = 0 := hfst _ hv
    subst a
    exact ⟨v, ⟨(0,v), hv, rfl⟩, rfl⟩
  obtain ⟨v, hv, σ, hσ, hσv, h₁, h₂⟩ := ih _ hd rfl (p := p ∘ l) (g := g ∘ l)
    (ht.image continuous_snd) (fun v hv ↦ (hp _ (hl v hv).1).comp (hl v hv).2)
    (fun v hv ↦ (hg _ (hl v hv).1).comp (hl v hv).2) (fun v hv ↦ hz _ (hl v hv).1) hi'
  exact ⟨l v, (hl v hv).1, l ∘ σ, (hl v hv).2.comp_of_eq hσ hσv, congrArg l hσv, h₁, h₂⟩

private theorem regular_on_slice {K B : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ K] [FiniteDimensional ℂ B]
    (ih : Selection (finrank ℂ K)) {t : Set (ℂ × K)} {q : ℂ × K → ℂ × B}
    (ht : IsCompact t) (ha : AnalyticOnNhd ℂ q t)
    (hfst : ∀ z ∈ t, (Prod.fst ∘ q) =ᶠ[𝓝 z] Prod.fst)
    (hi : (interior (q '' t)).Nonempty) : ∃ z ∈ t, Surjective (fderiv ℂ q z) := by
  obtain ⟨⟨c, b⟩, hb⟩ := hi
  let s := {v : K | (c, v) ∈ t}
  have hc : IsCompact s := (ht.image continuous_snd).of_isClosed_subset
    (ht.isClosed.preimage (continuous_const.prodMk continuous_id)) (fun v hv ↦ ⟨(c,v), hv, rfl⟩)
  let f : K → B := fun v ↦ ((q ∘ Prod.mk c) v).2
  have hf : AnalyticOnNhd ℂ f s := fun v hv ↦ ((ContinuousLinearMap.snd ℂ ℂ B).analyticAt _).comp
    ((ha (c,v) hv).comp (analyticAt_const.prod analyticAt_id))
  have hi' : b ∈ interior (f '' s) := by
    have h : Tendsto (Prod.mk c) (𝓝 b) (𝓝 (c,b)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (h (mem_interior_iff_mem_nhds.mp hb)) ?_)
    rintro y ⟨⟨a, v⟩, hv, he⟩
    have hac : a = c := (hfst _ hv).self_of_nhds.symm.trans (congrArg Prod.fst he)
    subst a
    exact ⟨v, hv, congrArg Prod.snd he⟩
  obtain ⟨v, hv, σ, hσ, hvσ, he, _⟩ := ih rfl hc hf (g := fun _ ↦ (0 : ℂ))
    (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ rfl) ⟨b, hi'⟩
  have hs := surjective_of_section (hf v hv) hσ hvσ he
  have d := (ha (c,v) hv).differentiableAt.hasFDerivAt
  have h₁ (w) : (fderiv ℂ q (c,v) w).1 = w.1 := DFunLike.congr_fun (d.fst.unique
    ((ContinuousLinearMap.fst ℂ ℂ K).hasFDerivAt.congr_of_eventuallyEq (hfst _ hv))) w
  unfold f at hs
  rw [(d.comp v ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).snd.fderiv] at hs
  refine ⟨(c,v), hv, ?_⟩
  rintro ⟨a,y⟩
  obtain ⟨w, hw⟩ := hs (y - (fderiv ℂ q (c,v) (a,0)).2)
  refine ⟨(0,w) + (a,0), Prod.ext ((h₁ _).trans (zero_add _)) ?_⟩
  rw [map_add]
  exact eq_sub_iff_add_eq.mp hw

/-- A nonconstant target coordinate with nonzero differential can be frozen on
both sides. A regular point on that slice is regular for the full projection. -/
private theorem regular_of_coord (ih : ∀ n < finrank ℂ W, Selection n)
    (hk : LargeAtEveryPoint p k) (hp : AnalyticOnNhd ℂ p k)
    (L : E →L[ℂ] ℂ) (hL : Surjective L) {x : W} (hx : x ∈ k)
    (hs : Surjective (fderiv ℂ (L ∘ p) x)) : ∃ y ∈ k, Surjective (fderiv ℂ p y) := by
  obtain ⟨hd, e, t, ht, hi, hcoord, hloc⟩ := cut_chart hk hx ((L.analyticAt _).comp (hp x hx)) hs
  obtain ⟨J, hJ⟩ := split_scalar _ hL
  have hq := fun z hz ↦ (J.toContinuousLinearMap.analyticAt _).comp
    ((hp _ (hloc z hz).2.1).comp (hloc z hz).2.2)
  have he : ∀ z ∈ t, (Prod.fst ∘ (J ∘ (p ∘ e.symm))) =ᶠ[𝓝 z] Prod.fst := by
    intro z hz
    filter_upwards [e.open_target.mem_nhds (hloc z hz).1] with w hw
    simp only [comp_apply, hJ]
    exact (hcoord (e.symm w)).symm.trans (congrArg Prod.fst (e.right_inv hw))
  have hi' := (hi.image J).mono (J.toHomeomorph.isOpenMap.image_interior_subset _)
  rw [image_image] at hi'
  obtain ⟨z, hz, hreg⟩ := regular_on_slice (ih _ hd) ht hq he hi'
  have ha := (hp _ (hloc z hz).2.1).differentiableAt
  have hb := (hloc z hz).2.2.differentiableAt
  rw [fderiv_comp _ J.toContinuousLinearMap.differentiableAt (ha.comp z hb),
    fderiv_comp _ ha hb, J.toContinuousLinearMap.fderiv] at hreg
  refine ⟨_, (hloc z hz).2.1, fun v ↦ ?_⟩
  obtain ⟨a, ha'⟩ := hreg (J v)
  exact ⟨fderiv ℂ e.symm z a, J.injective ha'⟩

omit [FiniteDimensional ℂ W] in
private theorem zero_derivative {x : W} (ha : AnalyticAt ℂ g x)
    (h : ∀ L : A →L[ℂ] ℂ, Surjective L → ¬ Surjective (fderiv ℂ (L ∘ g) x)) :
    fderiv ℂ g x = 0 := by
  ext v
  rw [zero_apply, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  let L := l.toContinuousLinearMap
  by_contra hn
  change L (fderiv ℂ g x v) ≠ 0 at hn
  have hs : Surjective (L.comp (fderiv ℂ g x)) := by
    intro c
    refine ⟨(c / L (fderiv ℂ g x v)) • v, ?_⟩
    rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ hn
  refine h L (fun c ↦ ?_) ?_
  · obtain ⟨u, hu⟩ := hs c
    exact ⟨_, hu⟩
  · rwa [(L.hasFDerivAt.comp x ha.differentiableAt.hasFDerivAt).fderiv]

/-- In the absence of a regular scalar cut, a zero first derivative on `k`
forces all positive order derivatives to vanish there. -/
private theorem higher_zero (hn : ∀ h : W → ℂ, (∀ x ∈ k, h x = 0) →
    ∀ x ∈ k, AnalyticAt ℂ h x → ¬ Surjective (fderiv ℂ h x)) (n : ℕ)
    (hg : AnalyticOnNhd ℂ g k) (hd : ∀ x ∈ k, fderiv ℂ g x = 0) {x : W} (hx : x ∈ k) :
    iteratedFDeriv ℂ (n + 1) g x = 0 := by
  induction n generalizing A with
  | zero =>
    ext v
    rw [iteratedFDeriv_succ_apply_right]
    simp [iteratedFDeriv_zero_apply, hd x hx]
  | succ n ih =>
    have hd' : ∀ y ∈ k, fderiv ℂ (fderiv ℂ g) y = 0 := by
      intro y hy
      apply zero_derivative (hg y hy).fderiv
      intro L _
      exact hn _ (fun z hz ↦ by simp [hd z hz]) y hy ((L.analyticAt _).comp (hg y hy).fderiv)
    have h := ih (g := fderiv ℂ g) (fun y hy ↦ (hg y hy).fderiv) hd'
    ext v
    rw [iteratedFDeriv_succ_apply_right]
    simp [h]

omit [FiniteDimensional ℂ W] in
private theorem constant_germ {x : W} (hg : AnalyticAt ℂ g x)
    (hd : ∀ n : ℕ, iteratedFDeriv ℂ (n + 1) g x = 0) : ∀ᶠ y in 𝓝 x, g y = g x := by
  obtain ⟨p, r, hp⟩ := hg
  have ht : Tendsto (fun y ↦ y - x) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun y : W ↦ y - x) from continuous_id.sub continuous_const).tendsto x
  filter_upwards [ht (Metric.eball_mem_nhds _ hp.r_pos)] with y hy
  have hs := hp.hasSum_iteratedFDeriv hy
  rw [add_sub_cancel] at hs
  refine hs.unique ?_
  convert (hasSum_single (0 : ℕ) ?_) using 1
  · simp [iteratedFDeriv_zero_apply]
  · rintro (_ | n) hn
    · exact (hn rfl).elim
    · simp [hd]

private theorem select (n : ℕ) : Selection n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W E A _ _ _ _ _ _ _ _ _ hn k p g hk hp hg hz hi
    subst n
    obtain ⟨s, hsk, ⟨x, hx⟩, hs⟩ := large_piece hk hp.continuousOn hi
    replace hp := hp.mono hsk
    replace hg := hg.mono hsk
    have hz' : ∀ y ∈ s, g y = 0 := fun _ hy ↦ hz _ (hsk hy)
    suffices SectionThrough p g s by
      obtain ⟨y, hy, h⟩ := this
      exact ⟨y, hsk hy, h⟩
    by_contra hno
    have hn (h : W → ℂ) (he : ∀ y ∈ s, h y = 0) (y) (hy : y ∈ s) (ha : AnalyticAt ℂ h y)
        (hd : Surjective (fderiv ℂ h y)) : False :=
      hno (solve_on_cut ih hs hp hg hz' he hy ha hd)
    have hdg (y) (hy : y ∈ s) : fderiv ℂ g y = 0 := by
      apply zero_derivative (hg y hy)
      intro L _
      exact hn _ (fun z hz ↦ by simp [hz' z hz]) y hy ((L.analyticAt _).comp (hg y hy))
    have hbad (y) (hy : y ∈ s) (hd : Surjective (fderiv ℂ p y)) : False := by
      obtain ⟨σ, hσ, hσy, he⟩ := analytic_section_of_submersion (hp y hy) hd
      refine hno ⟨y, hy, σ, hσ, hσy, he, ?_⟩
      have hflat := constant_germ (hg y hy) (fun m ↦ higher_zero hn m hg hdg hy)
      rw [hz' y hy] at hflat
      exact hσ.continuousAt.eventually (hσy.symm ▸ hflat : ∀ᶠ z in 𝓝 (σ (p y)), g z = 0)
    have hdp (y) (hy : y ∈ s) : fderiv ℂ p y = 0 := by
      apply zero_derivative (hp y hy)
      intro L hL hd
      obtain ⟨z, hz, hreg⟩ := regular_of_coord ih hs hp L hL hy hd
      exact hbad z hz hreg
    obtain ⟨t, _, ht, _, hi⟩ := hs x hx _
      (constant_germ (hp x hx) (fun m ↦ higher_zero hn m hp hdp hx))
    rcases subsingleton_or_nontrivial E with h | h
    · exact hbad x hx (fun _ ↦ ⟨0, Subsingleton.elim ..⟩)
    have hi' : (interior ({p x} : Set E)).Nonempty :=
      hi.mono (interior_mono (image_subset_iff.mpr ht))
    have := Module.punctured_nhds_neBot ℂ E (p x)
    rw [interior_singleton] at hi'
    exact hi'.ne_empty rfl

/-- A compact family of solutions whose projection has interior admits a local
analytic solution centred on that family. No smoothness of the zero set is assumed. -/
theorem sectionThrough_of_interior (hk : IsCompact k) (hp : AnalyticOnNhd ℂ p k)
    (hg : AnalyticOnNhd ℂ g k) (hz : ∀ x ∈ k, g x = 0)
    (hi : (interior (p '' k)).Nonempty) : SectionThrough p g k :=
  select _ rfl hk hp hg hz hi

end Selection

section Generic

/-- A solution germ within the given chart, with no differential condition imposed. -/
def sectionLocus (p : W → E) (g : W → A) (t : Set W) : Set E :=
  {y | ∃ σ : E → W, AnalyticAt ℂ σ y ∧ σ y ∈ t ∧ p ∘ σ =ᶠ[𝓝 y] id ∧ g ∘ σ =ᶠ[𝓝 y] 0}

variable {p : W → E} {g : W → A} {t : Set W}

omit [NormedSpace ℂ A] in
theorem isOpen_sectionLocus [CompleteSpace W] (ht : IsOpen t) : IsOpen (sectionLocus p g t) := by
  rw [isOpen_iff_eventually]
  rintro y ⟨σ, ha, hx, he, hg⟩
  filter_upwards [ha.eventually_analyticAt, ha.continuousAt.eventually (ht.eventually_mem hx),
    he.eventuallyEq_nhds, hg.eventuallyEq_nhds] with z hz hzt he' hg'
  exact ⟨σ, hz, hzt, he', hg'⟩

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ E] [FiniteDimensional ℂ A]

/-- The image of the relation missed by local solution germs is meagre. -/
theorem meagre_unlifted (ht : IsOpen t) (hp : AnalyticOnNhd ℂ p t) (hg : AnalyticOnNhd ℂ g t) :
    IsMeagre (p '' (t ∩ g ⁻¹' {0}) \ sectionLocus p g t) := by
  let u := sectionLocus p g t
  let b := (fun x ↦ (g x, p x)) ⁻¹' ({0} ×ˢ uᶜ) ∩ t
  have hloc : IsLocallyClosed b := by
    obtain ⟨c, hc, he⟩ := continuousOn_iff_isClosed.mp
      (hg.continuousOn.prodMk hp.continuousOn) _
      (isClosed_singleton.prod (isOpen_sectionLocus (g := g) (p := p) ht).isClosed_compl)
    exact (show b = c ∩ t from he).symm ▸ hc.isLocallyClosed.inter ht.isLocallyClosed
  have hsc : IsSigmaCompact b := by
    have := hloc.locallyCompactSpace
    rw [isSigmaCompact_iff_sigmaCompactSpace]
    infer_instance
  suffices IsMeagre (p '' b) by
    apply this.mono
    rintro _ ⟨⟨x, ⟨hx, hxg⟩, rfl⟩, hno⟩
    exact ⟨x, ⟨⟨hxg, hno⟩, hx⟩, rfl⟩
  obtain ⟨k, hk, he⟩ := hsc
  rw [← he, image_iUnion]
  apply isMeagre_iUnion
  intro n
  have hsub : k n ⊆ b := iUnion_subset_iff.mp he.subset n
  have hkt : k n ⊆ t := fun _ hx ↦ (hsub hx).2
  have hc := ((hk n).image_of_continuousOn (hp.continuousOn.mono hkt)).isClosed
  apply IsNowhereDense.isMeagre
  rw [hc.isNowhereDense_iff, ← not_nonempty_iff_eq_empty]
  intro hi
  obtain ⟨x, hx, σ, ha, heq, hσ, hzero⟩ := sectionThrough_of_interior (hk n) (hp.mono hkt)
    (hg.mono hkt) (fun _ hz ↦ (hsub hz).1.1) hi
  exact (hsub hx).1.2 ⟨σ, ha, heq.symm ▸ hkt hx, hσ, hzero⟩

variable {I : Type*} [Countable I] {s : Set E}

/-- Generic local sections for a countable family of analytic relations. It suffices
that the uncovered part of the test chart is meagre. The differential of the map
on each selected smooth parametrization is the identity on the test chart. -/
theorem dense_open_sections {t : I → Set W} {p : I → W → E} {g : I → W → A}
    (hs : IsOpen s) (ht : ∀ i, IsOpen (t i)) (hp : ∀ i, AnalyticOnNhd ℂ (p i) (t i))
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) (t i))
    (hcov : IsMeagre (s \ ⋃ i, p i '' (t i ∩ g i ⁻¹' {0}))) :
    ∃ u ⊆ s, IsOpen u ∧ s ⊆ closure u ∧ ∀ y ∈ u, ∃ i, ∃ σ : E → W,
      AnalyticAt ℂ σ y ∧ σ y ∈ t i ∧ p i ∘ σ =ᶠ[𝓝 y] id ∧ g i ∘ σ =ᶠ[𝓝 y] 0 ∧
      fderiv ℂ (p i ∘ σ) y = ContinuousLinearMap.id ℂ E ∧ Surjective (fderiv ℂ (p i) (σ y)) := by
  let u := ⋃ i, sectionLocus (p i) (g i) (t i)
  have hu : IsOpen u := isOpen_iUnion fun i ↦ isOpen_sectionLocus (ht i)
  have hm : IsMeagre (s \ u) := by
    refine (hcov.union (isMeagre_iUnion fun i ↦ meagre_unlifted (ht i) (hp i) (hg i))).mono ?_
    rintro y ⟨hy, hn⟩
    by_cases h : y ∈ ⋃ i, p i '' (t i ∩ g i ⁻¹' {0})
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact .inr (mem_iUnion.mpr ⟨i, hi, fun he ↦ hn (mem_iUnion.mpr ⟨i, he⟩)⟩)
    · exact .inl ⟨hy, h⟩
  refine ⟨s ∩ u, inter_subset_left, hs.inter hu, ?_, ?_⟩
  · intro y hy
    apply mem_closure_iff_frequently.mpr
    intro hn
    obtain ⟨v, hv, ho, hyy⟩ := mem_nhds_iff.mp ((hs.eventually_mem hy).and hn)
    refine not_isMeagre_of_isOpen ho ⟨y, hyy⟩ (hm.mono ?_)
    intro z hz
    exact ⟨(hv hz).1, fun h ↦ (hv hz).2 ⟨(hv hz).1, h⟩⟩
  · rintro y ⟨_, hy⟩
    obtain ⟨i, σ, ha, hx, he, hz⟩ := mem_iUnion.mp hy
    refine ⟨i, σ, ha, hx, he, hz, he.fderiv_eq.trans fderiv_id, ?_⟩
    have hey : p i (σ y) = y := he.self_of_nhds
    apply surjective_of_section (σ := σ) (hp i _ hx)
    · rwa [hey]
    · rw [hey]
    · rwa [hey]

end Generic

section Factor

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ E] [FiniteDimensional ℂ A]
  {I : Type*} [Countable I] {s : Set E} {r : I → Set W} {π : I → W → A} {τ : E → A}

omit [FiniteDimensional ℂ A] in
/-- For a covering by analytic charts, obtain actual submersive preimages on a
single dense open of the target, without a rank or equidimensionality assumption. -/
theorem generic_submersions {p : I → W → E} (hs : IsOpen s) (hr : ∀ i, IsOpen (r i))
    (hp : ∀ i, AnalyticOnNhd ℂ (p i) (r i)) (hcov : s ⊆ ⋃ i, p i '' r i) :
    ∃ u ⊆ s, IsOpen u ∧ s ⊆ closure u ∧ ∀ y ∈ u,
      ∃ i, ∃ w ∈ r i, p i w = y ∧ Surjective (fderiv ℂ (p i) w) := by
  obtain ⟨u, hus, ho, hd, hu⟩ := dense_open_sections (g := fun _ _ ↦ (0 : ℂ)) hs hr hp
    (fun _ _ _ ↦ analyticAt_const) (by simpa [sdiff_eq_empty.mpr hcov] using
      (IsMeagre.empty : IsMeagre (∅ : Set E)))
  refine ⟨u, hus, ho, hd, fun y hy ↦ ?_⟩
  obtain ⟨i, σ, _, hw, he, _, _, hj⟩ := hu y hy
  exact ⟨i, σ y, hw, he.self_of_nhds, hj⟩

/-- Apply selection to the actual fibre product in the ambient complex space.
The image of `τ` may be entirely exceptional. No map from the test chart into
the smooth part of the base is needed. -/
theorem generic_factorization (hs : IsOpen s) (hτ : AnalyticOnNhd ℂ τ s)
    (hr : ∀ i, IsOpen (r i)) (hπ : ∀ i, AnalyticOnNhd ℂ (π i) (r i))
    (hcov : IsMeagre (s \ τ ⁻¹' (⋃ i, π i '' r i))) :
    ∃ u ⊆ s, IsOpen u ∧ s ⊆ closure u ∧ ∀ y ∈ u,
      ∃ i, ∃ l : E → W, AnalyticAt ℂ l y ∧ l y ∈ r i ∧ π i ∘ l =ᶠ[𝓝 y] τ := by
  let t := fun i ↦ s ×ˢ r i
  let p : I → E × W → E := fun _ ↦ Prod.fst
  let g : I → E × W → A := fun i z ↦ π i z.2 - τ z.1
  have hp : ∀ i, AnalyticOnNhd ℂ (p i) (t i) := fun _ _ _ ↦
    (ContinuousLinearMap.fst ℂ E W).analyticAt _
  have hg : ∀ i, AnalyticOnNhd ℂ (g i) (t i) := fun i z hz ↦
    ((hπ i z.2 hz.2).comp ((ContinuousLinearMap.snd ℂ E W).analyticAt z)).sub
      ((hτ z.1 hz.1).comp ((ContinuousLinearMap.fst ℂ E W).analyticAt z))
  have hc : IsMeagre (s \ ⋃ i, p i '' (t i ∩ g i ⁻¹' {0})) := by
    apply hcov.mono
    rintro y ⟨hy, hn⟩
    refine ⟨hy, fun he ↦ ?_⟩
    obtain ⟨i, w, hw, hw'⟩ := mem_iUnion.mp he
    exact hn (mem_iUnion.mpr ⟨i, (y,w), ⟨⟨hy,hw⟩, sub_eq_zero.mpr hw'⟩, rfl⟩)
  obtain ⟨u, hus, ho, hd, hu⟩ := dense_open_sections hs (fun i ↦ hs.prod (hr i)) hp hg hc
  refine ⟨u, hus, ho, hd, fun y hy ↦ ?_⟩
  obtain ⟨i, σ, ha, hx, he, hz, _, _⟩ := hu y hy
  refine ⟨i, Prod.snd ∘ σ, ((ContinuousLinearMap.snd ℂ E W).analyticAt _).comp ha, hx.2, ?_⟩
  filter_upwards [he, hz] with z he' hz'
  have h₁ : (σ z).1 = z := he'
  have h₂ : π i (σ z).2 - τ (σ z).1 = 0 := hz'
  exact (sub_eq_zero.mp h₂).trans (congrArg τ h₁)

end Factor

section SingularChart

variable {V S : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup S] [NormedSpace ℂ S] {M : Model V} {F : A → Flag M}
  {X B : Set A} {s : Set E} {τ : E → A}

/-- Holomorphy of a lift on a possibly singular subset, in ordinary flag coordinates. -/
def HolomorphicOn (F : A → Flag M) (X : Set A) : Prop :=
  ∀ z ∈ X, ContinuousWithinAt F X z ∧
    AnalyticWithinAt ℂ (fun a ↦ (F z).chart (F a)) X z

/-- No horizontality is involved in passing from restricted holomorphic coordinates
on the singular space to ordinary coordinates on a smooth chart. -/
theorem HolomorphicOn.pullback (hF : HolomorphicOn F X) (hs : IsOpen s)
    (hτ : AnalyticOnNhd ℂ τ s) (hm : MapsTo τ s X) {y : E} (hy : y ∈ s) :
    ContinuousAt (F ∘ τ) y ∧ AnalyticAt ℂ (fun z ↦ (F (τ y)).chart (F (τ z))) y := by
  obtain ⟨hc, ha⟩ := hF _ (hm hy)
  refine ⟨(hc.comp (hτ y hy).continuousAt.continuousWithinAt hm).continuousAt (hs.mem_nhds hy), ?_⟩
  obtain ⟨p, hp⟩ := ha.comp (hτ y hy).analyticWithinAt hm
  exact ⟨p, (hasFPowerSeriesWithinAt_iff_of_nhds _ _ (hs.mem_nhds hy)).mp hp⟩

/-- Relative closedness on each smooth test chart. -/
theorem isClosed_horizontal (hF : HolomorphicOn F X) (hs : IsOpen s)
    (hτ : AnalyticOnNhd ℂ τ s) (hm : MapsTo τ s X) :
    IsClosed {y : s | Horizontal (fun z ↦ (F (τ z)).fil) y.val} := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨hc, ha⟩ := hF.pullback hs hτ hm y.property
  have hh := mem_closure_image continuous_subtype_val.continuousAt hy
  refine horizontal_of_closure (F := F ∘ τ) hh hc ha ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hw

/-- Ordinary local coordinates of the smooth locus. The horizontal hypothesis
is imposed only on the given smooth parametrization `q` at its centre. -/
def SmoothCharts (S : Type) [NormedAddCommGroup S] [NormedSpace ℂ S]
    (F : A → Flag M) (X B : Set A) : Prop :=
  ∀ z ∈ B, ∃ (c : A → S) (q : S → A), AnalyticWithinAt ℂ c X z ∧
    q ∘ c =ᶠ[𝓝[X] z] id ∧ Horizontal (fun u ↦ (F (q u)).fil) (c z)

omit [FiniteDimensional ℂ V] in
/-- Transfer the original smooth chart equation to a point over the smooth locus. -/
theorem SmoothCharts.pullback (hB : SmoothCharts S F X B) (hs : IsOpen s)
    (hτ : AnalyticOnNhd ℂ τ s) (hm : MapsTo τ s X) {y : E} (hy : y ∈ s) (hb : τ y ∈ B) :
    Horizontal (fun z ↦ (F (τ z)).fil) y := by
  obtain ⟨c, q, hc, he, hh⟩ := hB _ hb
  have ha : AnalyticAt ℂ (c ∘ τ) y := by
    obtain ⟨p, hp⟩ := hc.comp (hτ y hy).analyticWithinAt hm
    exact ⟨p, (hasFPowerSeriesWithinAt_iff_of_nhds _ _ (hs.mem_nhds hy)).mp hp⟩
  have ht : Tendsto τ (𝓝 y) (𝓝[X] (τ y)) := tendsto_nhdsWithin_iff.mpr
    ⟨(hτ y hy).continuousAt, (hs.eventually_mem hy).mono fun _ hz ↦ hm hz⟩
  refine (hh.comp (φ := c ∘ τ) (z := y) ha).congr ?_
  exact (he.comp_tendsto ht).fun_comp (fun z ↦ (F z).fil)

/-- First extension, on every resolution chart, including exceptional points. -/
theorem horizontal_on_resolution (hF : HolomorphicOn F X) (hB : SmoothCharts S F X B)
    (hs : IsOpen s) (hτ : AnalyticOnNhd ℂ τ s) (hm : MapsTo τ s X)
    (hd : s ⊆ closure (s ∩ τ ⁻¹' B)) : ∀ y ∈ s, Horizontal (fun z ↦ (F (τ z)).fil) y := by
  intro y hy
  obtain ⟨hc, ha⟩ := hF.pullback hs hτ hm hy
  exact horizontal_of_closure (F := F ∘ τ) (hd hy) hc ha
    (fun _ hz ↦ hB.pullback hs hτ hm hz.1 hz.2)

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ E] {I : Type*} [Countable I]
  {π : I → W → A} {r : I → Set W}

/-- Descent from the actual charts of a smooth refinement. Countable coverage
suffices to obtain the submersive points. The commutative square is checked on
points of an open chart, and the lifts agree as germs by composition. -/
theorem horizontal_of_covering_refinement {R : Type} [NormedAddCommGroup R]
    [NormedSpace ℂ R] [CompleteSpace R] {ρ : I → R → A} {d : I → Set R}
    {q : I → W → R} {p : I → W → E}
    (hF : HolomorphicOn F X) (hB : SmoothCharts S F X B)
    (hd : ∀ i, IsOpen (d i)) (hρ : ∀ i, AnalyticOnNhd ℂ (ρ i) (d i))
    (hX : ∀ i, MapsTo (ρ i) (d i) X) (hb : ∀ i, d i ⊆ closure (d i ∩ ρ i ⁻¹' B))
    (hs : IsOpen s) (hτ : AnalyticOnNhd ℂ τ s) (hm : MapsTo τ s X)
    (hr : ∀ i, IsOpen (r i)) (hp : ∀ i, AnalyticOnNhd ℂ (p i) (r i))
    (hq : ∀ i, AnalyticOnNhd ℂ (q i) (r i)) (hq' : ∀ i, MapsTo (q i) (r i) (d i))
    (he : ∀ i, EqOn (ρ i ∘ q i) (τ ∘ p i) (r i)) (hcov : s ⊆ ⋃ i, p i '' r i) :
    ∀ y ∈ s, Horizontal (fun z ↦ (F (τ z)).fil) y := by
  have hres := fun i ↦ horizontal_on_resolution hF hB (hd i) (hρ i) (hX i) (hb i)
  obtain ⟨u, _, _, hu, hreg⟩ := generic_submersions hs hr hp hcov
  intro y hy
  obtain ⟨hc, ha⟩ := hF.pullback hs hτ hm hy
  refine horizontal_of_closure (F := F ∘ τ) (hu hy) hc ha ?_
  intro z hz
  obtain ⟨i, w, hw, rfl, hsur⟩ := hreg z hz
  have hcomp := (hres i _ (hq' i hw)).comp (hq i w hw)
  have he' : ρ i ∘ q i =ᶠ[𝓝 w] τ ∘ p i := (hr i).eventually_mem hw |>.mono fun _ ha ↦ he i ha
  exact horizontal_of_submersion (f := fun z ↦ (F (τ z)).fil) (hp i w hw) hsur
    (hcomp.congr (he'.fun_comp (fun a ↦ (F a).fil)))

variable [FiniteDimensional ℂ A]

/-- Once the first extension is available, the comparison germs needed for
horizontal descent follow from coverage of the test chart. -/
theorem horizontal_of_chart_images (hF : HolomorphicOn F X)
    (hr : ∀ i, IsOpen (r i)) (hπ : ∀ i, AnalyticOnNhd ℂ (π i) (r i))
    (hres : ∀ i, ∀ w ∈ r i, Horizontal (fun z ↦ (F (π i z)).fil) w)
    (hs : IsOpen s) (hτ : AnalyticOnNhd ℂ τ s) (hm : MapsTo τ s X)
    (hcov : IsMeagre (s \ τ ⁻¹' (⋃ i, π i '' r i))) :
    ∀ y ∈ s, Horizontal (fun z ↦ (F (τ z)).fil) y := by
  obtain ⟨u, _, _, hu, hfac⟩ := generic_factorization hs hτ hr hπ hcov
  intro y hy
  obtain ⟨hc, ha⟩ := hF.pullback hs hτ hm hy
  refine horizontal_of_closure (F := F ∘ τ) (hu hy) hc ha ?_
  intro z hz
  obtain ⟨i, l, hl, hlr, he⟩ := hfac z hz
  exact ((hres i _ hlr).comp hl).congr (he.fun_comp (fun a ↦ (F a).fil))

/-- The two extensions of §4.1 in an embedded singular chart. On the second leg
we construct the local lift to the resolution from the analytic fibre product.
Only the uncovered part of the *test chart* has to be meagre. -/
theorem horizontal_of_resolution_charts (hF : HolomorphicOn F X) (hB : SmoothCharts S F X B)
    (hr : ∀ i, IsOpen (r i)) (hπ : ∀ i, AnalyticOnNhd ℂ (π i) (r i))
    (hX : ∀ i, MapsTo (π i) (r i) X) (hb : ∀ i, r i ⊆ closure (r i ∩ π i ⁻¹' B))
    (hs : IsOpen s) (hτ : AnalyticOnNhd ℂ τ s) (hm : MapsTo τ s X)
    (hcov : IsMeagre (s \ τ ⁻¹' (⋃ i, π i '' r i))) :
    ∀ y ∈ s, Horizontal (fun z ↦ (F (τ z)).fil) y := by
  exact horizontal_of_chart_images hF hr hπ
    (fun i ↦ horizontal_on_resolution hF hB (hr i) (hπ i) (hX i) (hb i)) hs hτ hm hcov

end SingularChart

section Proper

/-- For a proper map of dense image, even the closure of the inverse image of
`U` covers the base if `U` is dense. A cover of this closed part reduces, near
any given base point, to finitely many images. -/
theorem finite_images_near {Y T I : Type*} [TopologicalSpace Y] [TopologicalSpace T]
    {ρ : Y → T} (hp : IsProperMap ρ) (hd : DenseRange ρ) {U : Set T} (hu : Dense U)
    {v : I → Set Y} (ho : ∀ i, IsOpen (v i)) (hc : closure (ρ ⁻¹' U) ⊆ ⋃ i, v i)
    (x : T) : ∃ J : Finset I, ∀ᶠ z in 𝓝 x, ∃ i : J, ∃ y ∈ v i, ρ y = z := by
  let C := closure (ρ ⁻¹' U)
  have hC : IsClosed C := isClosed_closure
  have hcov (z : T) : z ∈ ρ '' C := by
    refine closure_minimal (s := U) ?_ (hp.isClosedMap C hC) (hu z)
    intro a ha
    have ha' : a ∈ range ρ := by
      rw [← hp.isClosed_range.closure_eq]
      exact hd a
    obtain ⟨y, rfl⟩ := ha'
    exact ⟨y, subset_closure ha, rfl⟩
  have hK : IsCompact ((ρ ⁻¹' {x}) ∩ C) :=
    (hp.isCompact_preimage isCompact_singleton).inter_right hC
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover v ho (inter_subset_right.trans hc)
  let V := ⋃ i ∈ J, v i
  have hV : IsOpen V := isOpen_biUnion fun i _ ↦ ho i
  have hn : x ∉ ρ '' (C \ V) := by
    rintro ⟨y, ⟨hy, hn⟩, he⟩
    exact hn (hJ ⟨he, hy⟩)
  refine ⟨J, ?_⟩
  filter_upwards [(hp.isClosedMap _ (hC.inter hV.isClosed_compl)).isOpen_compl.mem_nhds hn]
    with z hz
  obtain ⟨y, hy, he⟩ := hcov z
  have h : y ∈ V := by_contra fun h ↦ hz ⟨y, ⟨hy, h⟩, he⟩
  obtain ⟨i, hi, hv⟩ := mem_iUnion₂.mp h
  exact ⟨⟨i, hi⟩, y, hv, he⟩

end Proper

end Positive.HorizontalExtension
end
