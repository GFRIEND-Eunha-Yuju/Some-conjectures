import Q478.ResolutionNeighborhood
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Theorem 6.1: scalar descent on a modification

For a proper modification of a smooth base, prove scalar pushforward and
connectedness of the fibres using removable singularities in complex charts.
The alternative maximum principle argument on compact fibres works without a
specified inverse. We then combine the shrinking and continuation results with
analytic and horizontal descent, including for charts pulled back to a common
resolution.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Q478.Res

variable {E Y X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace X]

/-- Local reachability by holomorphic discs in the fibre. The parameter domain
may depend on both points. Only the relative topology of `K` is used. -/
def FibreDiscs (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    (K : Set Y) : Prop :=
  ∀ y ∈ K, ∀ᶠ z in 𝓝[K] y, ∃ (d : ℂ → Y) (S : Set ℂ), IsOpen S ∧ IsPreconnected S ∧
    (0 : ℂ) ∈ S ∧ (1 : ℂ) ∈ S ∧ d 0 = y ∧ d 1 = z ∧ MapsTo d S K ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, E) d S

/-- Maximum modulus propagates along the discs, including across intersections
of branches. In particular this does not require `K` to be a manifold. -/
theorem FibreDiscs.scalar_constant {K : Set Y} (hd : FibreDiscs E K)
    (hk : IsCompact K) (hc : IsPreconnected K) {u : Y → ℂ}
    (hu : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) u K) : (u '' K).Subsingleton := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨p, hp, hm⟩ := hk.exists_isMaxOn ⟨a, ha⟩ hu.continuousOn.norm
  let S := {z : K | u z.val = u p}
  have hS : IsClopen S := by
    refine ⟨isClosed_eq hu.continuousOn.domRestrict
      continuous_const, isOpen_iff_mem_nhds.mpr ?_⟩
    intro y hy
    have hye : u y.val = u p := hy
    have hloc : ∀ᶠ z in 𝓝[K] y.val, u z = u p := by
      filter_upwards [hd y.val y.property] with z hz
      obtain ⟨d, B, ho, hB, h0, h1, e0, e1, hmem, hdiff⟩ := hz
      have hmax : IsMaxOn (norm ∘ u ∘ d) B 0 := by
        intro t ht
        change ‖u (d t)‖ ≤ ‖u (d 0)‖
        rw [e0, hye]
        exact hm (hmem ht)
      have e : (u ∘ d) 1 = (u ∘ d) 0 := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hB ho
        (mdifferentiableOn_iff_differentiableOn.mp (hu.comp hdiff hmem)) h0 hmax h1
      simpa only [Function.comp_apply, e1, e0, hye] using e
    have ht : Tendsto (Subtype.val : K → Y) (𝓝 y) (𝓝[K] y.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall fun z : K ↦ z.property⟩
    exact ht.eventually hloc
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hc
  have eq : S = univ := hS.eq_univ ⟨⟨p, hp⟩, rfl⟩
  have he (x : K) : u x.val = u p := show x ∈ S from eq.symm ▸ mem_univ _
  exact (he ⟨a, ha⟩).trans (he ⟨b, hb⟩).symm

/-- It suffices that in coordinates the germ at each point is a union of complex
linear subspaces through that point, for example coordinate branches. The same
radius must work for all branches at a given point, but can vary with the point. -/
theorem fibreDiscs_of_linear_branches [IsManifold 𝓘(ℂ, E) 1 Y] {K : Set Y}
    (h : ∀ y ∈ K, let e := chartAt E y
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in 𝓝[K] y, ∃ L : Submodule ℂ E, e z - e y ∈ L ∧
        ∀ v ∈ L, ‖v‖ < r → e y + v ∈ e.target ∧ e.symm (e y + v) ∈ K) :
    FibreDiscs E K := by
  intro y hy
  let e := chartAt E y
  have hye : y ∈ e.source := mem_chart_source E y
  obtain ⟨r, hr, hL⟩ := h y hy
  have near : ∀ᶠ z in 𝓝 y, e z ∈ ball (e y) (r / 2) :=
    (e.continuousAt hye).eventually (ball_mem_nhds _ (half_pos hr))
  filter_upwards [hL, near.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hye)] with z hz hnorm hes
  obtain ⟨L, hLz, hbranch⟩ := hz
  let a := e z - e y
  have ha : ‖a‖ < r / 2 := by simpa only [mem_ball, dist_eq_norm, a] using hnorm
  let d (t : ℂ) := e y + t • a
  have hm (t : ℂ) (ht : t ∈ ball (0 : ℂ) 2) : d t ∈ e.target ∧ e.symm (d t) ∈ K := by
    apply hbranch _ (L.smul_mem t hLz)
    rw [norm_smul]
    have ht' : ‖t‖ < 2 := by simpa using ht
    exact (mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)).trans_lt (by linarith)
  refine ⟨e.symm ∘ d, ball 0 2, isOpen_ball, (convex_ball _ _).isPreconnected,
    by simp, by simp, ?_, ?_, fun t ht ↦ (hm t ht).2, ?_⟩
  · simp only [Function.comp_apply, d, zero_smul, add_zero, e.left_inv hye]
  · simp only [Function.comp_apply, d, a, one_smul, add_sub_cancel, e.left_inv hes]
  · have hd : Differentiable ℂ d := by unfold d; fun_prop
    have he : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 e.symm e.target := contMDiffOn_chart_symm
    exact (he.mdifferentiableOn (by simp)).comp
      (mdifferentiableOn_iff_differentiableOn.mpr hd.differentiableOn) (fun t ht ↦ (hm t ht).1)

private theorem descend_constant_scalar (π : Y → X) (hπ : IsProperMap π) {U : Set X}
    (hfib : ∀ x ∈ U, (π ⁻¹' {x}).Nonempty) {u : Y → ℂ} (hu : ContinuousOn u (π ⁻¹' U))
    (hconst : ∀ x ∈ U, (u '' (π ⁻¹' {x})).Subsingleton) :
    ∃ v : X → ℂ, ContinuousOn v U ∧ EqOn (v ∘ π) u (π ⁻¹' U) ∧
      ∀ w : X → ℂ, EqOn (w ∘ π) u (π ⁻¹' U) → EqOn w v U := by
  classical
  choose s hs using fun x : U ↦ hfib x x.property
  let v (x : X) := if hx : x ∈ U then u (s ⟨x, hx⟩) else 0
  have he : EqOn (v ∘ π) u (π ⁻¹' U) := by
    intro y hy
    change π y ∈ U at hy
    change v (π y) = u y
    rw [show v (π y) = u (s ⟨π y, hy⟩) by simp [v, hy]]
    exact hconst _ hy ⟨_, hs ⟨π y, hy⟩, rfl⟩ ⟨y, rfl, rfl⟩
  refine ⟨v, ?_, he, ?_⟩
  · have hq := (hπ.isClosedMap.restrictPreimage U).isQuotientMap
      hπ.continuous.restrictPreimage (fun x ↦ ⟨⟨s x, show π (s x) ∈ U from
        (show π (s x) = x.val from hs x).symm ▸ x.property⟩, Subtype.ext (hs x)⟩)
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hq.continuous_iff.mpr (hu.domRestrict.congr (fun z ↦ (he z.property).symm))
  · intro w hw x hx
    obtain ⟨y, hy⟩ := hfib x hx
    change π y = x at hy
    subst x
    exact (hw (show y ∈ π ⁻¹' U from hx)).trans (he hx).symm

/-- The continuous part of scalar pushforward follows from properness and the
fibre geometry. Uniqueness is on the given set. -/
theorem continuous_scalar_descent (π : Y → X) (hπ : IsProperMap π) {U : Set X}
    (hfib : ∀ x ∈ U, IsConnected (π ⁻¹' {x}))
    (hd : ∀ x ∈ U, FibreDiscs E (π ⁻¹' {x})) {u : Y → ℂ}
    (hu : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) u (π ⁻¹' U)) :
    ∃ v : X → ℂ, ContinuousOn v U ∧ EqOn (v ∘ π) u (π ⁻¹' U) ∧
      ∀ w : X → ℂ, EqOn (w ∘ π) u (π ⁻¹' U) → EqOn w v U := by
  refine descend_constant_scalar π hπ (fun x hx ↦ (hfib x hx).nonempty) hu.continuousOn ?_
  exact fun x hx ↦ (hd x hx).scalar_constant (hπ.isCompact_preimage isCompact_singleton)
    (hfib x hx).isPreconnected (hu.mono (preimage_mono (singleton_subset_iff.mpr hx)))

/-! ## A removable analytic hypersurface in a smooth chart

We translate a small transverse disc. The values on its boundary, viewed in a
finite product of spaces of continuous functions, depend analytically on the
translation. Maximum modulus and Hahn–Banach realize evaluation at the centre
as one bounded linear functional on that product. This avoids any assumption
of joint analyticity of a separately holomorphic function. -/

namespace TransverseDisc

section Series

variable {T : Type} [TopologicalSpace T] [CompactSpace T]

private def pointwise {n : ℕ} (p : E [×n]→L[ℂ] ℂ) :
    C(T, E) [×n]→L[ℂ] C(T, ℂ) where
  toFun m := ⟨fun t ↦ p (fun i ↦ m i t), p.cont.comp (continuous_pi fun i ↦ (m i).continuous)⟩
  map_update_add' m i a b := by
    ext1 t
    have upd (u : C(T, E)) : (fun j ↦ Function.update m i u j t) =
        Function.update (fun j ↦ m j t) i (u t) := by
      funext j
      by_cases h : j = i <;> simp [h]
    change p _ = p _ + p _
    rw [upd, upd, upd, ContinuousMap.add_apply, p.map_update_add]
  map_update_smul' m i c a := by
    ext1 t
    have upd (u : C(T, E)) : (fun j ↦ Function.update m i u j t) =
        Function.update (fun j ↦ m j t) i (u t) := by
      funext j
      by_cases h : j = i <;> simp [h]
    change p _ = c • p _
    rw [upd, upd, ContinuousMap.smul_apply, p.map_update_smul]
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun x : (Fin n → C(T, E)) × T ↦ p (fun i ↦ x.1 i x.2)
    exact p.cont.comp (continuous_pi fun i ↦ ((continuous_apply i).comp continuous_fst).eval
      continuous_snd)

private theorem pointwise_bound {n : ℕ} (p : E [×n]→L[ℂ] ℂ) (m : Fin n → C(T, E)) :
    ‖pointwise p m‖ ≤ ‖p‖ * ∏ i, ‖m i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  refine (p.le_opNorm (fun i ↦ m i t)).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
    (fun i _ ↦ (m i).norm_coe_le_norm t)) (norm_nonneg _)

private noncomputable def series (p : FormalMultilinearSeries ℂ E ℂ) :
    FormalMultilinearSeries ℂ C(T, E) C(T, ℂ) := fun n ↦ pointwise (p n)

private theorem series_radius (p : FormalMultilinearSeries ℂ E ℂ) :
    p.radius ≤ (series (T := T) p).radius :=
  FormalMultilinearSeries.radius_le_of_le fun n ↦
    ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (pointwise_bound (T := T) (p n))

/-- One power series gives a uniform analytic family on each compact patch. -/
private theorem patch {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ} {c : E} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall f p c r) (w : C(T, E)) (hw : w ∈ eball 0 r) :
    ∃ g : E → C(T, ℂ), AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝 (0 : E), ∀ t, g z t = f (c + w t + z) := by
  let q := series (T := T) p
  have hr : r ≤ q.radius := hp.r_le.trans (series_radius p)
  have hq := q.hasFPowerSeriesOnBall (hp.r_pos.trans_le hr)
  let L : E →L[ℂ] C(T, E) := ContinuousLinearMap.const ℂ T
  let a (z : E) := w + L z
  have ha : AnalyticAt ℂ a 0 := analyticAt_const.add (L.analyticAt 0)
  have hw' : a 0 ∈ eball 0 r := by simpa [a] using hw
  refine ⟨q.sum ∘ a, (hq.analyticAt_of_mem (eball_subset_eball hr hw')).comp ha, ?_⟩
  filter_upwards [ha.continuousAt.preimage_mem_nhds (isOpen_eball.mem_nhds hw')] with z hz
  intro t
  have hz' : a z ∈ eball 0 r := hz
  have ht : a z t ∈ eball 0 r := by
    rw [mem_eball_zero_iff] at hz' ⊢
    apply lt_of_le_of_lt _ hz'
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((a z).norm_coe_le_norm t)
  have e := (ContinuousMap.evalCLM ℂ (M := ℂ) t).hasSum (hq.hasSum (eball_subset_eball hr hz'))
  rw [zero_add] at e
  have he : q.sum (a z) t = f (c + a z t) := e.unique (hp.hasSum ht)
  rw [add_assoc]
  exact he

end Series

/-- A single analytic family gives the boundary values on `S` by linear functionals
of norm at most one. The neighbourhood in the translation variable is uniform. -/
private def BoundaryValues (f : E → ℂ) (δ : ℂ → E) (S : Set ℂ) : Prop :=
  ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B) (g : E → B),
    AnalyticAt ℂ g 0 ∧ ∃ U ∈ 𝓝 (0 : E), ∀ t ∈ S, ∃ ℓ : B →L[ℂ] ℂ,
      (∀ b, ‖ℓ b‖ ≤ ‖b‖) ∧ ∀ z ∈ U, ℓ (g z) = f (δ t + z)

private theorem boundaryValues {f : E → ℂ} {δ : ℂ → E} (hd : Continuous δ)
    {K : Set ℂ} (hk : IsCompact K) (hf : ∀ t ∈ K, AnalyticAt ℂ f (δ t)) : BoundaryValues f δ K := by
  refine hk.induction_on ?_ ?_ ?_ ?_
  · exact ⟨ℂ, inferInstance, inferInstance, fun _ ↦ 0, analyticAt_const,
      univ, univ_mem, fun _ h ↦ False.elim h⟩
  · rintro S T h ⟨B, i, j, g, hg, U, hU, he⟩
    exact ⟨B, i, j, g, hg, U, hU, fun t ht ↦ he t (h ht)⟩
  · rintro S T ⟨B, _, _, g, hg, U, hU, he⟩ ⟨C, _, _, k, hk', V, hV, hd'⟩
    refine ⟨B × C, inferInstance, inferInstance, _, hg.prod hk', U ∩ V, inter_mem hU hV, ?_⟩
    rintro t (ht | ht)
    · obtain ⟨ℓ, hℓ, hl⟩ := he t ht
      exact ⟨ℓ.comp (ContinuousLinearMap.fst ℂ B C), fun b ↦
        (hℓ b.1).trans (norm_fst_le b), fun z hz ↦ hl z hz.1⟩
    · obtain ⟨ℓ, hℓ, hl⟩ := hd' t ht
      exact ⟨ℓ.comp (ContinuousLinearMap.snd ℂ B C), fun b ↦
        (hℓ b.2).trans (norm_snd_le b), fun z hz ↦ hl z hz.2⟩
  · intro t ht
    obtain ⟨p, r, hp⟩ := hf t ht
    obtain ⟨a, _, ha, har⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp.r_pos
    have ha' := ENNReal.ofReal_pos.mp ha
    have hn := hd.continuousAt.preimage_mem_nhds (ball_mem_nhds (δ t) ha')
    obtain ⟨b, hb, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
    let T := closedBall t b
    let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_closedBall t b)
    let w : C(T, E) := ⟨fun x ↦ δ x - δ t, (hd.comp continuous_subtype_val).sub continuous_const⟩
    have hw : w ∈ eball 0 r := by
      apply eball_subset_eball har.le
      rw [eball_ofReal, mem_ball, dist_zero_right, ContinuousMap.norm_lt_iff _ ha']
      intro x
      exact (dist_eq_norm (δ x) (δ t)) ▸ (show dist (δ x) (δ t) < a from hsub x.property)
    obtain ⟨g, hg, h⟩ := patch hp w hw
    refine ⟨T, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hb),
      C(T, ℂ), inferInstance, inferInstance, g, hg, _, h, ?_⟩
    intro s hs
    refine ⟨ContinuousMap.evalCLM ℂ ⟨s, hs⟩, fun k ↦ k.norm_coe_le_norm _, ?_⟩
    intro z hz
    have he : g z ⟨s, hs⟩ = f (δ t + (δ s - δ t) + z) := hz ⟨s, hs⟩
    rw [add_sub_cancel] at he
    exact he

section Evaluation

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {r : ℝ}
  {l : ℂ → B →L[ℂ] ℂ}

private def Trace (r : ℝ) (l : ℂ → B →L[ℂ] ℂ) (b : B) (u : ℂ → ℂ) : Prop :=
  DiffContOnCl ℂ u (ball 0 r) ∧ ∀ t ∈ sphere (0 : ℂ) r, u t = l t b

private theorem Trace.add {b c : B} {u v : ℂ → ℂ} (h : Trace r l b u) (k : Trace r l c v) :
    Trace r l (b + c) (u + v) :=
  ⟨h.1.add k.1, fun t ht ↦ by rw [Pi.add_apply, h.2 t ht, k.2 t ht, map_add]⟩

private theorem Trace.smul {b : B} {u : ℂ → ℂ} (h : Trace r l b u) (c : ℂ) :
    Trace r l (c • b) (c • u) :=
  ⟨h.1.const_smul c, fun t ht ↦ by rw [Pi.smul_apply, h.2 t ht, map_smul]⟩

/-- Centre evaluation on the subspace of boundary data arising from holomorphic
discs is a contraction. Extend it to all the data by Hahn–Banach. -/
private theorem centre (hr : 0 < r) (hl : ∀ t ∈ sphere (0 : ℂ) r, ∀ b, ‖l t b‖ ≤ ‖b‖) :
    ∃ L : B →L[ℂ] ℂ, ∀ b u, Trace r l b u → L b = u 0 := by
  have bound {b : B} {u : ℂ → ℂ} (hu : Trace r l b u) : ‖u 0‖ ≤ ‖b‖ := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hu.1 _
      (subset_closure (mem_ball_self hr))
    rw [frontier_ball _ hr.ne']
    intro t ht
    rw [hu.2 t ht]
    exact hl t ht b
  have unique {b : B} {u v : ℂ → ℂ} (hu : Trace r l b u) (hv : Trace r l b v) : u 0 = v 0 := by
    have hz : Trace r l 0 (u - v) := ⟨hu.1.sub hv.1, fun t ht ↦ by
      rw [Pi.sub_apply, hu.2 t ht, hv.2 t ht, sub_self, map_zero]⟩
    have hnorm : ‖u 0 - v 0‖ ≤ 0 := by simpa only [Pi.sub_apply, norm_zero] using bound hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
  let S : Submodule ℂ B := {
    carrier := {b | ∃ u, Trace r l b u}
    zero_mem' := ⟨fun _ ↦ 0, diffContOnCl_const, fun t _ ↦ (map_zero _).symm⟩
    add_mem' := by rintro b c ⟨u, hu⟩ ⟨v, hv⟩; exact ⟨_, hu.add hv⟩
    smul_mem' := by rintro c b ⟨u, hu⟩; exact ⟨_, hu.smul c⟩ }
  choose u hu using fun b : S ↦ (show ∃ v, Trace r l b.val v from b.property)
  let A : S →ₗ[ℂ] ℂ := {
    toFun := fun b ↦ u b 0
    map_add' := fun b c ↦ unique (hu (b + c)) ((hu b).add (hu c))
    map_smul' := fun c b ↦ unique (hu (c • b)) ((hu b).smul c) }
  let F := A.mkContinuous 1 fun b ↦ (bound (hu b)).trans_eq (one_mul ‖b‖).symm
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq S F
  exact ⟨L, fun b v hv ↦ (hL ⟨b, v, hv⟩).trans (unique (hu ⟨b, v, hv⟩) hv)⟩

end Evaluation

/-- Boundary analyticity and holomorphy on each nearby disc imply joint
analyticity of the centre value with respect to the translation. -/
theorem analyticAt_centre {f : E → ℂ} {δ : ℂ → E} (hd : Continuous δ) {r : ℝ} (hr : 0 < r)
    (hb : ∀ t ∈ sphere (0 : ℂ) r, AnalyticAt ℂ f (δ t))
    (hi : ∀ᶠ z in 𝓝 (0 : E), DiffContOnCl ℂ (fun t ↦ f (δ t + z)) (ball 0 r)) :
    AnalyticAt ℂ f (δ 0) := by
  classical
  obtain ⟨B, _, _, g, hg, U, hU, he⟩ := boundaryValues hd (isCompact_sphere _ _) hb
  have h (t : ℂ) : ∃ ℓ : B →L[ℂ] ℂ, t ∈ sphere (0 : ℂ) r →
      (∀ b, ‖ℓ b‖ ≤ ‖b‖) ∧ ∀ z ∈ U, ℓ (g z) = f (δ t + z) := by
    by_cases ht : t ∈ sphere (0 : ℂ) r
    · obtain ⟨ℓ, hℓ⟩ := he t ht
      exact ⟨ℓ, fun _ ↦ hℓ⟩
    · exact ⟨0, fun k ↦ (ht k).elim⟩
  choose l hl using h
  obtain ⟨L, hL⟩ := centre (l := l) hr (fun t ht ↦ (hl t ht).1)
  have hzero : AnalyticAt ℂ (fun z ↦ f (δ 0 + z)) 0 := by
    apply ((L.analyticAt _).comp hg).congr
    filter_upwards [hU, hi] with z hz hzi
    exact hL (g z) (fun t ↦ f (δ t + z)) ⟨hzi, fun t ht ↦ ((hl t ht).2 z hz).symm⟩
  have ha : AnalyticAt ℂ (fun y ↦ y - δ 0) (δ 0) := analyticAt_id.sub analyticAt_const
  simpa only [Function.comp_def, add_sub_cancel] using hzero.comp_of_eq ha (sub_self _)

private theorem isolated {a : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a (ball 0 2)) (ha1 : a 1 ≠ 0)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) 2) : ∀ᶠ s in 𝓝[≠] t, a s ≠ 0 := by
  rcases (ha t ht).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact (ha1 (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected ht h (show (1 : ℂ) ∈ ball (0 : ℂ) 2 by simp))).elim
  · exact h

end TransverseDisc

/-- A locally bounded scalar function, analytic away from one nonzero analytic
hypersurface germ, extends analytically. The extension keeps all the values at
points of continuity. No value on the exceptional set is needed for the bound. -/
theorem exists_analyticAt_of_bounded_off_zero {x : E} {f h : E → ℂ} {C : ℝ}
    (hc : ∀ᶠ y in 𝓝 x, h y ≠ 0 → ‖f y‖ ≤ C) (ha : AnalyticAt ℂ h x)
    (hn : ∃ᶠ y in 𝓝 x, h y ≠ 0) (hf : ∀ᶠ y in 𝓝 x, h y ≠ 0 → AnalyticAt ℂ f y) :
    ∃ g : E → ℂ, AnalyticAt ℂ g x ∧ ∀ y, ContinuousAt f y → g y = f y := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hc.and (ha.eventually_analyticAt.and hf))
  obtain ⟨y, hy, hy'⟩ := (hn.and_eventually (ball_mem_nhds x (show 0 < ε / 4 by positivity))).exists
  let v := y - x
  let δ (t : ℂ) := x + t • v
  have hδ (t : ℂ) : AnalyticAt ℂ δ t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hδ1 : δ 1 = y := by simp [δ, v]
  have hδ0 : δ 0 = x := by simp [δ]
  have small : ∀ᶠ z in 𝓝 (0 : E), ∀ t ∈ ball (0 : ℂ) 2, δ t + z ∈ ball x ε := by
    filter_upwards [ball_mem_nhds (0 : E) (half_pos hε)] with z hz t ht
    have hv : ‖v‖ < ε / 4 := by simpa only [mem_ball, dist_eq_norm, v] using hy'
    have ht' : ‖t‖ < 2 := by simpa using ht
    have hz' : ‖z‖ < ε / 2 := by simpa using hz
    rw [mem_ball, dist_eq_norm, show δ t + z - x = t • v + z by unfold δ; abel]
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul]
    linarith [mul_le_mul_of_nonneg_right ht'.le (norm_nonneg v)]
  have good (t : ℂ) (ht : t ∈ ball (0 : ℂ) 2) : δ t ∈ ball x ε := by
    simpa only [add_zero] using small.self_of_nhds t ht
  have hline : AnalyticOnNhd ℂ (h ∘ δ) (ball 0 2) := fun t ht ↦
    (hball (good t ht)).2.1.comp (hδ t)
  have hne : (h ∘ δ) 1 ≠ 0 := by simpa only [Function.comp_apply, hδ1] using hy
  have hpunct := TransverseDisc.isolated hline hne (mem_ball_self (by norm_num))
  obtain ⟨W, hw, hw'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpunct
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hw (ball_mem_nhds _
    (show (0 : ℝ) < 2 by norm_num)))
  have hr := half_pos hR
  have hin : closedBall (0 : ℂ) (R / 2) ⊆ W ∩ ball 0 2 :=
    (closedBall_subset_ball (half_lt_self hR)).trans hsub
  let g (w : E) := limUnder (𝓝[≠] (0 : ℂ)) (fun u ↦ f (w + u • v))
  have agree (w : E) (hw : ContinuousAt f w) : g w = f w := by
    have ht : Tendsto (fun u : ℂ ↦ w + u • v) (𝓝[≠] 0) (𝓝 w) := by
      simpa using ((show Continuous (fun u : ℂ ↦ w + u • v) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact (hw.tendsto.comp ht).limUnder_eq
  have regular (w : E) (hw : w ∈ ball x ε) (hne : h w ≠ 0) : AnalyticAt ℂ g w := by
    apply ((hball hw).2.2 hne).congr
    filter_upwards [isOpen_ball.mem_nhds hw, (hball hw).2.1.continuousAt.eventually_ne hne]
      with u hu hnu
    exact (agree u ((hball hu).2.2 hnu).continuousAt).symm
  have hb (t : ℂ) (ht : t ∈ sphere (0 : ℂ) (R / 2)) : AnalyticAt ℂ g (δ t) := by
    have ht' := hin (sphere_subset_closedBall ht)
    apply regular _ (good t ht'.2)
    apply hw'
    exact ⟨ht'.1, fun e ↦ hr.ne (by simpa only [mem_sphere, show t = 0 from e, dist_self] using ht)⟩
  refine ⟨g, ?_, agree⟩
  suffices AnalyticAt ℂ g (δ 0) by rwa [hδ0] at this
  apply TransverseDisc.analyticAt_centre (continuous_iff_continuousAt.mpr
    (fun t ↦ (hδ t).continuousAt)) hr hb
  have hnear : ∀ᶠ z in 𝓝 (0 : E), h (δ 1 + z) ≠ 0 :=
    ((hball (good 1 (by simp))).2.1.continuousAt.comp_of_eq
      (continuousAt_const.add continuousAt_id) (add_zero _)).eventually_ne (by
        change h (δ 1 + 0) ≠ 0
        rw [add_zero]
        exact hne)
  filter_upwards [small, hnear] with z hz hnz
  let d (t : ℂ) := δ t + z
  have ad (t : ℂ) : AnalyticAt ℂ d t := (hδ t).add analyticAt_const
  have ah : AnalyticOnNhd ℂ (h ∘ d) (ball 0 2) := fun t ht ↦
    (hball (hz t ht)).2.1.comp (f := d) (ad t)
  have diff (t : ℂ) (ht : t ∈ ball (0 : ℂ) 2) : DifferentiableAt ℂ (g ∘ d) t := by
    have punct := (TransverseDisc.isolated ah hnz ht).and
      (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht))
    have hd : ∀ᶠ s in 𝓝[≠] t, DifferentiableAt ℂ (f ∘ d) s := by
      filter_upwards [punct] with s hs
      exact (((hball (hz s hs.2)).2.2 hs.1).comp (f := d) (ad s)).differentiableAt
    have hl := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd (by
      refine ⟨C + ‖f (d t)‖, ?_⟩
      rw [eventually_map]
      filter_upwards [punct] with s hs
      exact (norm_sub_le _ _).trans (add_le_add ((hball (hz s hs.2)).1 hs.1) le_rfl))
    have shift : Tendsto (fun u : ℂ ↦ t + u) (𝓝[≠] 0) (𝓝[≠] t) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa using ((show Continuous (fun u : ℂ ↦ t + u) by fun_prop).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact fun h ↦ hu (add_left_cancel (show t + u = t + 0 by rw [add_zero]; exact h))
    have eq : g (d t) = limUnder (𝓝[≠] t) (f ∘ d) := by
      apply Tendsto.limUnder_eq
      apply (hl.comp shift).congr'
      exact Eventually.of_forall fun u ↦ congrArg f (show d (t + u) = d t + u • v by
        unfold d δ; rw [add_smul]; abel)
    apply AnalyticAt.differentiableAt
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [punct] with s hs
      exact ((regular _ (hz s hs.2) hs.1).comp (f := d) (ad s)).differentiableAt
    · rw [continuousAt_iff_punctured_nhds, Function.comp_apply, eq]
      refine hl.congr' ?_
      filter_upwards [punct] with s hs
      exact (agree _ ((hball (hz s hs.2)).2.2 hs.1).continuousAt).symm
  refine ⟨fun t ht ↦ (diff t (hin (ball_subset_closedBall ht)).2).differentiableWithinAt, ?_⟩
  rw [closure_ball _ hr.ne']
  exact fun t ht ↦ (diff t (hin ht).2).continuousAt.continuousWithinAt

/-- Removability across the zero set of a nonzero analytic germ, in arbitrary
complex normed dimension. `h` need only vanish on the possible exceptional set.
The function already has a continuous extension, for instance by proper descent. -/
theorem analyticAt_of_continuous_off_zero {x : E} {f h : E → ℂ}
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (ha : AnalyticAt ℂ h x)
    (hn : ∃ᶠ y in 𝓝 x, h y ≠ 0) (hf : ∀ᶠ y in 𝓝 x, h y ≠ 0 → AnalyticAt ℂ f y) :
    AnalyticAt ℂ f x := by
  have hb : ∀ᶠ y in 𝓝 x, h y ≠ 0 → ‖f y‖ ≤ ‖f x‖ + 1 := by
    filter_upwards [hc.self_of_nhds.norm.eventually (gt_mem_nhds (lt_add_one _))] with y hy _
    exact le_of_lt hy
  obtain ⟨g, hg, he⟩ := exists_analyticAt_of_bounded_off_zero hb ha hn hf
  exact hg.congr (hc.mono fun y hy ↦ he y hy)

/-! ## The analytic isomorphism locus and descent -/

variable {M F D : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [ChartedSpace M X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace D] [ChartedSpace F D]

/-- A pointwise description of the regular locus of a modification. Locally,
outside the zeros of a nonzero holomorphic germ there are analytic sections.
The sections need neither agree nor be specified on the exceptional locus. -/
def AnalyticSections (M E : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace M X] [ChartedSpace E Y]
    (π : Y → X) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ h : X → ℂ, ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ) ω h x ∧ (∃ᶠ t in 𝓝 x, h t ≠ 0) ∧
    ∀ᶠ t in 𝓝 x, h t ≠ 0 → ∃ s : X → Y, ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ, E) ω s t ∧
      π ∘ s =ᶠ[𝓝 t] id

variable {π : Y → X} {U : Set X}

theorem AnalyticSections.dense (hs : AnalyticSections M E π U) (hU : IsOpen U) :
    U ⊆ closure {t ∈ U | ∃ s : X → Y, MDifferentiableAt 𝓘(ℂ, M) 𝓘(ℂ, E) s t ∧
      π ∘ s =ᶠ[𝓝 t] id} := by
  intro x hx
  obtain ⟨h, _, hn, hl⟩ := hs x hx
  apply mem_closure_iff_frequently.mpr
  apply (hn.and_eventually (hl.and (hU.eventually_mem hx))).mono
  rintro t ⟨ht, ht', htu⟩
  obtain ⟨s, hd, he⟩ := ht' ht
  exact ⟨htu, s, hd.mdifferentiableAt (by simp), he⟩

/-- Removability for manifold-valued maps in source and target charts. -/
theorem contMDiffAt_of_continuous_off_zero [IsManifold 𝓘(ℂ, M) ω X]
    [IsManifold 𝓘(ℂ, F) ω D] [FiniteDimensional ℂ F] {x : X} {g : X → D} {h : X → ℂ}
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt g y) (ha : ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ) ω h x)
    (hn : ∃ᶠ y in 𝓝 x, h y ≠ 0)
    (hf : ∀ᶠ y in 𝓝 x, h y ≠ 0 → ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ, F) ω g y) :
    ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ, F) ω g x := by
  let e := chartAt M x
  let d := chartAt F (g x)
  have hx : x ∈ e.source := mem_chart_source M x
  have ht := e.map_source hx
  have hback : Tendsto e.symm (𝓝 (e x)) (𝓝 x) :=
    by simpa only [e.left_inv hx] using (e.continuousAt_symm ht).tendsto
  have hd : ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, F) ω d d.source := contMDiffOn_chart
  have he : ContMDiffOn 𝓘(ℂ, M) 𝓘(ℂ, M) ω e.symm e.target := contMDiffOn_chart_symm
  have hne : ∃ᶠ z in 𝓝 (e x), (h ∘ e.symm) z ≠ 0 := by
    intro hzero
    apply hn
    filter_upwards [(e.continuousAt hx).eventually hzero, e.open_source.mem_nhds hx] with y hy hys
    simpa only [Function.comp_apply, e.left_inv hys] using hy
  have han : AnalyticAt ℂ (h ∘ e.symm) (e x) := by
    have hh : ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ) ω h (e.symm (e x)) := by rwa [e.left_inv hx]
    exact (contMDiffAt_iff_contDiffAt.mp
      (hh.comp (e x) (he.contMDiffAt (e.open_target.mem_nhds ht)))).analyticAt
  have near := (e.open_target.eventually_mem ht).and (hback.eventually ((hc.and hf).and
    (hc.self_of_nhds.eventually (d.open_source.eventually_mem (mem_chart_source F (g x))))))
  have scalar (L : F →L[ℂ] ℂ) : AnalyticAt ℂ (L ∘ d ∘ g ∘ e.symm) (e x) := by
    refine analyticAt_of_continuous_off_zero ?_ han hne ?_
    · filter_upwards [near] with z hz
      exact L.continuous.continuousAt.comp (f := d ∘ g ∘ e.symm)
        ((d.continuousAt hz.2.2).comp (f := g ∘ e.symm)
        (hz.2.1.1.comp (e.continuousAt_symm hz.1)))
    · filter_upwards [near] with z hz hnz
      have g' := hz.2.1.2 hnz
      have he' := he.contMDiffAt (e.open_target.mem_nhds hz.1)
      have hd' := hd.contMDiffAt (d.open_source.mem_nhds hz.2.2)
      exact (L.analyticAt _).comp (contMDiffAt_iff_contDiffAt.mp
        (hd'.comp z (g'.comp z he'))).analyticAt
  apply contMDiffAt_iff.mpr
  refine ⟨hc.self_of_nhds, ?_⟩
  let A := (Module.finBasis ℂ F).equivFunL
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
    ← A.comp_contDiffAt_iff, contDiffAt_pi]
  intro i
  exact (scalar ((ContinuousLinearMap.proj i).comp A.toContinuousLinearMap)).contDiffAt

/-- For a map already descended continuously, the regular locus alone suffices.
This requires neither scalar pushforward nor any condition on special fibres. -/
theorem AnalyticSections.analytic_descent [IsManifold 𝓘(ℂ, M) ω X]
    [IsManifold 𝓘(ℂ, F) ω D] [FiniteDimensional ℂ F]
    (hs : AnalyticSections M E π U) (hπ : Continuous π) (hU : IsOpen U) {g : X → D}
    (hc : ContinuousOn g U) (ha : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (g ∘ π) (π ⁻¹' U)) :
    ContMDiffOn 𝓘(ℂ, M) 𝓘(ℂ, F) ω g U := by
  intro x hx
  obtain ⟨h, hh, hn, hl⟩ := hs x hx
  refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_of_continuous_off_zero ?_ hh hn ?_)
  · exact (hU.eventually_mem hx).mono (fun _ ht ↦ hc.continuousAt (hU.mem_nhds ht))
  filter_upwards [hl, hU.mem_nhds hx] with t ht htU hnt
  obtain ⟨s, hd, he⟩ := ht hnt
  have heq : π (s t) = t := he.self_of_nhds
  have hm : s t ∈ π ⁻¹' U := show π (s t) ∈ U from heq.symm ▸ htU
  apply ((ha.contMDiffAt ((hU.preimage hπ).mem_nhds hm)).comp t hd).congr_of_eventuallyEq
  exact he.symm.fun_comp g

/-- The full scalar direct-image input of `analytic_descent_of_scalar_pushforward`,
proved simultaneously for every open subset of the smooth base. -/
theorem scalar_pushforward_of_fibreDiscs [IsManifold 𝓘(ℂ, M) ω X]
    (hs : AnalyticSections M E π U) (hπ : IsProperMap π)
    (hfib : ∀ x ∈ U, IsConnected (π ⁻¹' {x})) (hd : ∀ x ∈ U, FibreDiscs E (π ⁻¹' {x}))
    (V : Set X) (hV : IsOpen V) (hvu : V ⊆ U) (u : Y → ℂ)
    (hu : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω u (π ⁻¹' V)) :
    ∃ v : X → ℂ, ContMDiffOn 𝓘(ℂ, M) 𝓘(ℂ) ω v V ∧ EqOn (v ∘ π) u (π ⁻¹' V) := by
  obtain ⟨v, hv, he, _⟩ := continuous_scalar_descent π hπ (fun x hx ↦ hfib x (hvu hx))
    (fun x hx ↦ hd x (hvu hx)) (hu.mdifferentiableOn (by simp))
  have hs' : AnalyticSections M E π V := fun x hx ↦ hs x (hvu hx)
  exact ⟨v, hs'.analytic_descent hπ.continuous hV hv (hu.congr he), he⟩

private theorem tangent_of_eq_near {f k : X → D} (v : TangentBundle 𝓘(ℂ, M) X)
    (h : f =ᶠ[𝓝 v.proj] k) : tangentMap 𝓘(ℂ, M) 𝓘(ℂ, F) f v = tangentMap 𝓘(ℂ, M) 𝓘(ℂ, F) k v := by
  have hn : {x | f x = k x} ∈ 𝓝 v.proj := h
  have he := tangentMapWithin_congr (I := 𝓘(ℂ, M)) (I' := 𝓘(ℂ, F)) (f := f) (f₁ := k)
    (s := {x | f x = k x}) (fun _ hx ↦ hx) v (mem_of_mem_nhds hn)
  unfold tangentMapWithin at he
  rw [mfderivWithin_of_mem_nhds hn, mfderivWithin_of_mem_nhds hn] at he
  exact he

/-- Analyticity and horizontality descend from the same sections. The chain rule
is applied to the sections themselves, so even differentiability of `π` and a
separate generic rank hypothesis can be omitted. -/
theorem AnalyticSections.horizontal_descent [IsManifold 𝓘(ℂ, M) ω X]
    [IsManifold 𝓘(ℂ, F) ω D] [FiniteDimensional ℂ F]
    (hs : AnalyticSections M E π U) (hπ : Continuous π) (hU : IsOpen U) {g : X → D}
    (hc : ContinuousOn g U) (ha : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (g ∘ π) (π ⁻¹' U))
    {H : Set (TangentBundle 𝓘(ℂ, F) D)} (hH : IsClosed H)
    (hhor : ∀ v : TangentBundle 𝓘(ℂ, E) Y, π v.proj ∈ U →
      tangentMap 𝓘(ℂ, E) 𝓘(ℂ, F) (g ∘ π) v ∈ H) :
    ContMDiffOn 𝓘(ℂ, M) 𝓘(ℂ, F) ω g U ∧ ∀ v : TangentBundle 𝓘(ℂ, M) X, v.proj ∈ U →
      tangentMap 𝓘(ℂ, M) 𝓘(ℂ, F) g v ∈ H := by
  have hg := hs.analytic_descent hπ hU hc ha
  let S := {t ∈ U | ∃ s : X → Y, MDifferentiableAt 𝓘(ℂ, M) 𝓘(ℂ, E) s t ∧ π ∘ s =ᶠ[𝓝 t] id}
  have onS : ∀ v : TangentBundle 𝓘(ℂ, M) X, v.proj ∈ S → tangentMap 𝓘(ℂ, M) 𝓘(ℂ, F) g v ∈ H := by
    rintro v ⟨hv, s, hd, he⟩
    have heq : π (s v.proj) = v.proj := he.self_of_nhds
    have hu : π (s v.proj) ∈ U := heq.symm ▸ hv
    have habove := (ha.contMDiffAt ((hU.preimage hπ).mem_nhds
      (show s v.proj ∈ π ⁻¹' U from hu))).mdifferentiableAt (by simp)
    have he' : g =ᶠ[𝓝 v.proj] (g ∘ π) ∘ s := he.symm.fun_comp g
    rw [tangent_of_eq_near v he', tangentMap_comp_at v habove hd]
    exact hhor _ hu
  let pr : TangentBundle 𝓘(ℂ, M) X → X := fun v ↦ v.proj
  have hop : IsOpenMap pr := FiberBundle.isOpenMap_proj M (TangentSpace 𝓘(ℂ, M) (M := X))
  have ht : ContinuousOn (tangentMap 𝓘(ℂ, M) 𝓘(ℂ, F) g) (pr ⁻¹' U) := by
    apply (hg.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).congr
    intro v hv
    unfold tangentMapWithin tangentMap
    rw [mfderivWithin_of_mem_nhds (hU.mem_nhds (show v.proj ∈ U from hv))]
  refine ⟨hg, fun v hv ↦ ?_⟩
  have hvS : v ∈ closure (pr ⁻¹' S) :=
    hop.preimage_closure_subset_closure_preimage (hs.dense hU hv)
  have hpr : Continuous pr := FiberBundle.continuous_proj M (TangentSpace 𝓘(ℂ, M) (M := X))
  exact hH.mem_of_frequently_of_tendsto ((mem_closure_iff_frequently.mp hvS).mono onS)
    (ht.continuousAt ((hU.preimage hpr).mem_nhds hv))

/-! ## Proper modifications of a smooth target -/

/-- The inverse over the complement of a hypersurface, with the marked fibre
contained in the closure of its graph upstairs. The equation and the inverse
are local to each base point. The density clause excludes vertical components. -/
def ModificationCharts (M E : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace M X] [ChartedSpace E Y]
    (π : Y → X) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ (h : X → ℂ) (s : X → Y), ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ) ω h x ∧
    (∃ᶠ t in 𝓝 x, h t ≠ 0) ∧
    (∀ᶠ t in 𝓝 x, h t ≠ 0 → ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ, E) ω s t ∧ π (s t) = t) ∧
    ∀ y, π y = x → ∃ᶠ z in 𝓝 y, h (π z) ≠ 0 ∧ s (π z) = z

private theorem analytic_scalar_near [IsManifold 𝓘(ℂ, M) ω X] {h : X → ℂ} {x : X}
    (hh : ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ) ω h x) : ∀ᶠ t in 𝓝 x, ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ) ω h t := by
  let e := chartAt M x
  have hx : x ∈ e.source := mem_chart_source M x
  have he : ContMDiffOn 𝓘(ℂ, M) 𝓘(ℂ, M) ω e e.source := contMDiffOn_chart
  have hd : ContMDiffOn 𝓘(ℂ, M) 𝓘(ℂ, M) ω e.symm e.target := contMDiffOn_chart_symm
  have hh' : ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ) ω h (e.symm (e x)) := by rwa [e.left_inv hx]
  have ha : AnalyticAt ℂ (h ∘ e.symm) (e x) := (contMDiffAt_iff_contDiffAt.mp
    (hh'.comp (e x) (hd.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))))).analyticAt
  filter_upwards [(e.continuousAt hx).eventually ha.eventually_analyticAt,
    e.open_source.mem_nhds hx] with t ht ht'
  apply ((contMDiffAt_iff_contDiffAt.mpr ht.contDiffAt).comp t
    (he.contMDiffAt (e.open_source.mem_nhds ht'))).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds ht'] with y hy
  simp only [Function.comp_apply, e.left_inv hy]

theorem ModificationCharts.sections [IsManifold 𝓘(ℂ, M) ω X]
    (hm : ModificationCharts M E π U) : AnalyticSections M E π U := by
  intro x hx
  obtain ⟨h, s, hh, hn, hs, _⟩ := hm x hx
  refine ⟨h, hh, hn, ?_⟩
  filter_upwards [hs.eventually_nhds, analytic_scalar_near hh] with t ht hat hnt
  refine ⟨s, (ht.self_of_nhds hnt).1, ?_⟩
  filter_upwards [ht, hat.continuousAt.eventually_ne hnt] with w hw hnw
  exact (hw hnw).2

theorem ModificationCharts.nonempty (hm : ModificationCharts M E π U) (hπ : IsProperMap π)
    {x : X} (hx : x ∈ U) : (π ⁻¹' {x}).Nonempty := by
  obtain ⟨h, s, _, hn, hs, _⟩ := hm x hx
  have hr : x ∈ range π := hπ.isClosed_range.mem_of_frequently_of_tendsto
    ((hn.and_eventually hs).mono fun t ht ↦ ⟨s t, (ht.2 ht.1).2⟩) tendsto_id
  exact hr

/-- On the whole compact fibre, every holomorphic scalar germ has the same
value. Properness bounds the scalar on one saturated neighbourhood. The
extension downstairs then agrees at every point by the graph density clause. -/
theorem ModificationCharts.scalar_constant [IsManifold 𝓘(ℂ, M) ω X] [IsManifold 𝓘(ℂ, E) ω Y]
    (hm : ModificationCharts M E π U) (hπ : IsProperMap π) {x : X} (hx : x ∈ U) {u : Y → ℂ}
    (hu : ∀ y, π y = x → ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω u y) :
    (u '' (π ⁻¹' {x})).Subsingleton := by
  obtain ⟨h, s, hh, hn, hs, hd⟩ := hm x hx
  have hk := hπ.isCompact_preimage (isCompact_singleton (x := x))
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (f := u)
    (fun y hy ↦ (hu y hy).continuousAt.continuousWithinAt)
  let A := {y | ‖u y‖ < C + 1 ∧ ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω u y}
  have hA : π ⁻¹' {x} ⊆ interior A := by
    intro y hy
    exact mem_interior_iff_mem_nhds.mpr (((hu y hy).continuousAt.norm.eventually
      (gt_mem_nhds (lt_of_le_of_lt (hC y hy) (lt_add_one C)))).and (analytic_scalar_near (hu y hy)))
  obtain ⟨V, hV, hxV, hsub⟩ := shrink_under_closed_map hπ.isClosedMap isOpen_interior hA
  have good : ∀ᶠ t in 𝓝 x, h t ≠ 0 → ‖(u ∘ s) t‖ ≤ C + 1 ∧
      ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ) ω (u ∘ s) t := by
    filter_upwards [hs, hV.mem_nhds hxV] with t ht htv hnt
    have hst : s t ∈ A := interior_subset (hsub (show π (s t) ∈ V from (ht hnt).2.symm ▸ htv))
    exact ⟨hst.1.le, hst.2.comp t (ht hnt).1⟩
  let e := chartAt M x
  have he : x ∈ e.source := mem_chart_source M x
  have ht := e.map_source he
  have hback : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv he] using (e.continuousAt_symm ht).tendsto
  have hdif : ContMDiffOn 𝓘(ℂ, M) 𝓘(ℂ, M) ω e.symm e.target := contMDiffOn_chart_symm
  have hne : ∃ᶠ z in 𝓝 (e x), (h ∘ e.symm) z ≠ 0 := by
    intro hz
    apply hn
    filter_upwards [(e.continuousAt he).eventually hz, e.open_source.mem_nhds he] with t htz hte
    simpa only [Function.comp_apply, e.left_inv hte] using htz
  have han : AnalyticAt ℂ (h ∘ e.symm) (e x) := by
    have hh' : ContMDiffAt 𝓘(ℂ, M) 𝓘(ℂ) ω h (e.symm (e x)) := by rwa [e.left_inv he]
    exact (contMDiffAt_iff_contDiffAt.mp
      (hh'.comp (e x) (hdif.contMDiffAt (e.open_target.mem_nhds ht)))).analyticAt
  let f := (u ∘ s) ∘ e.symm
  have bound : ∀ᶠ z in 𝓝 (e x), (h ∘ e.symm) z ≠ 0 → ‖f z‖ ≤ C + 1 :=
    (hback.eventually good).mono fun _ hz hnz ↦ (hz hnz).1
  have reg : ∀ᶠ z in 𝓝 (e x), (h ∘ e.symm) z ≠ 0 → AnalyticAt ℂ f z := by
    filter_upwards [hback.eventually good, e.open_target.mem_nhds ht] with z hz hzt hnz
    exact (contMDiffAt_iff_contDiffAt.mp ((hz hnz).2.comp z
      (hdif.contMDiffAt (e.open_target.mem_nhds hzt)))).analyticAt
  obtain ⟨g, hg, heq⟩ := exists_analyticAt_of_bounded_off_zero bound han hne reg
  have value (y : Y) (hy : π y = x) : u y = g (e x) := by
    have hp : Tendsto π (𝓝 y) (𝓝 x) := hy ▸ hπ.continuous.tendsto y
    have ht' := (e.continuousAt he).tendsto.comp hp
    refine tendsto_nhds_unique_of_frequently_eq (hu y hy).continuousAt.tendsto
      (hg.continuousAt.tendsto.comp ht') ?_
    apply ((hd y hy).and_eventually ((ht'.eventually reg).and
      (hp.eventually (e.open_source.eventually_mem he)))).mono
    rintro z ⟨⟨hnz, hsz⟩, hz, hze⟩
    have hz' : (h ∘ e.symm) (e (π z)) ≠ 0 := by rwa [Function.comp_apply, e.left_inv hze]
    change u z = g (e (π z))
    rw [heq (e (π z)) (hz hz').continuousAt]
    simp only [f, Function.comp_apply, e.left_inv hze, hsz]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact (value a ha).trans (value b hb).symm

/-- A disconnected compact fibre would admit an analytic germ taking two
values, by separating its two compact pieces in the Hausdorff space upstairs. -/
theorem ModificationCharts.connected [IsManifold 𝓘(ℂ, M) ω X] [IsManifold 𝓘(ℂ, E) ω Y]
    [T2Space Y] (hm : ModificationCharts M E π U) (hπ : IsProperMap π)
    (x : X) (hx : x ∈ U) : IsConnected (π ⁻¹' {x}) := by
  classical
  refine ⟨hm.nonempty hπ hx, isPreconnected_closed_iff.mpr ?_⟩
  rintro A B hA hB hc ⟨a, ha⟩ ⟨b, hb⟩
  by_contra hempty
  have hd : Disjoint (π ⁻¹' {x} ∩ A) (π ⁻¹' {x} ∩ B) :=
    disjoint_left.mpr (fun z hz hz' ↦ hempty ⟨z, hz.1, hz.2, hz'.2⟩)
  have hk := hπ.isCompact_preimage (isCompact_singleton (x := x))
  obtain ⟨R, S, hr, hs, hR, hS, hrs⟩ := SeparatedNhds.of_isCompact_isCompact
    (hk.inter_right hA) (hk.inter_right hB) hd
  let u (y : Y) : ℂ := if y ∈ R then 0 else 1
  have left (y : Y) (hy : y ∈ R) : u y = 0 := by simp [u, hy]
  have right (y : Y) (hy : y ∈ S) : u y = 1 := by
    simp [u, show y ∉ R from fun h ↦ disjoint_left.mp hrs h hy]
  have hu : ∀ y, π y = x → ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω u y := by
    intro y hy
    rcases hc hy with h | h
    · exact (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((hr.eventually_mem (hR ⟨hy, h⟩)).mono left)
    · exact (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq
        ((hs.eventually_mem (hS ⟨hy, h⟩)).mono right)
  exact zero_ne_one (hm.scalar_constant hπ hx hu ⟨a, ha.1, left a (hR ha)⟩
    ⟨b, hb.1, right b (hS hb)⟩)

/-- Full scalar pushforward over every open subset of a proper modification of
a smooth base. This route needs no hypotheses on the individual fibres. -/
theorem ModificationCharts.scalar_pushforward [IsManifold 𝓘(ℂ, M) ω X]
    [IsManifold 𝓘(ℂ, E) ω Y] (hm : ModificationCharts M E π U) (hπ : IsProperMap π)
    (V : Set X) (hV : IsOpen V) (hvu : V ⊆ U) (u : Y → ℂ)
    (hu : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω u (π ⁻¹' V)) :
    ∃ v : X → ℂ, ContMDiffOn 𝓘(ℂ, M) 𝓘(ℂ) ω v V ∧ EqOn (v ∘ π) u (π ⁻¹' V) := by
  have hc (x : X) (hx : x ∈ V) : (u '' (π ⁻¹' {x})).Subsingleton := by
    apply hm.scalar_constant hπ (hvu hx)
    intro y hy
    exact hu.contMDiffAt ((hV.preimage hπ.continuous).mem_nhds (show π y ∈ V from hy.symm ▸ hx))
  obtain ⟨v, hv, he, _⟩ := descend_constant_scalar π hπ (fun _ hx ↦ hm.nonempty hπ (hvu hx))
    hu.continuousOn hc
  have hs : AnalyticSections M E π V := fun x hx ↦ hm.sections x (hvu hx)
  exact ⟨v, hs.analytic_descent hπ.continuous hV hv (hu.congr he), he⟩

/-! ## From local branches on the resolution to a horizontal germ downstairs -/

open LiftGerm

variable {I G P : Type*} {W : I → Set Y} {b : I → G → Y → D}

/-- Continue on a saturated neighbourhood obtained from just the marked fibre.
Taking connected components of charts also allows disconnected pullback charts. -/
theorem LiftGerm.continue_near_fibre [T2Space Y] [BaireSpace Y] [T2Space D] [Countable G]
    (hπ : IsProperMap π) {y₀ : Y} (hk : FibreAssembly (π ⁻¹' {π y₀})) (hU : U ∈ 𝓝 (π y₀))
    (ho : ∀ i, IsOpen (W i)) (cover : ∀ y, ∃ i, y ∈ W i)
    (hb : ∀ i a, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (b i a) (W i))
    (compat : ∀ i j a y, y ∈ W i → y ∈ W j → ∃ c, b i a y = b j c y)
    (i : I) (a : G) (hi : y₀ ∈ W i) :
    ∃ V : Set X, IsOpen V ∧ π y₀ ∈ V ∧ V ⊆ U ∧ ∃ L : Y → D,
      L =ᶠ[𝓝 y₀] b i a ∧ ∀ y ∈ π ⁻¹' V, ∃ j c, y ∈ W j ∧ L =ᶠ[𝓝 y] b j c := by
  let : Nonempty G := ⟨a⟩
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  let R (j : I × Y) := connectedComponentIn (W j.1) j.2
  let B (j : I × Y) := b j.1
  have hr (j : I × Y) : IsOpen (R j) := (ho j.1).connectedComponentIn
  have hs (j : I × Y) : R j ⊆ W j.1 := connectedComponentIn_subset _ _
  have hc : ∀ y, ∃ j, y ∈ R j := by
    intro y
    obtain ⟨j, hj⟩ := cover y
    exact ⟨(j, y), mem_connectedComponentIn hj⟩
  have cov := analytic_covering (b := B) hr (fun _ ↦ isPreconnected_connectedComponentIn) hc
    (fun j c ↦ (hb j.1 c).mono (hs j)) (fun j k c y hj hk ↦
      compat j.1 k.1 c y (hs j hj) (hs k hk))
  obtain ⟨V, hV, h₀, hvu, _, lift⟩ := resolution_lift_near_fibre E π hπ (π y₀) hk
    isOpen_univ (subset_univ _) hU
  let z₀ : ↥(π ⁻¹' V) := ⟨y₀, h₀⟩
  have h₀' : y₀ ∈ R (i, y₀) := mem_connectedComponentIn hi
  obtain ⟨A, hA₀, hA⟩ := lift cov z₀ (sectionAt R B (i, y₀) a ⟨y₀, h₀'⟩) rfl
  let l := fun z ↦ (A z).germ.value
  let L := Function.extend Subtype.val l (b i a)
  have agree (z : ↥(π ⁻¹' V)) (j : I × Y) (c : G) (hz : A z ∈ sheet R B j c) :
      L =ᶠ[𝓝 z.val] B j c := by
    apply (hV.preimage hπ.continuous).isOpenMap_subtype_val.nhds_le z
    change ∀ᶠ w in 𝓝 z, L w.val = B j c w.val
    filter_upwards [((sheet_open j c (hr j)).preimage A.continuous).mem_nhds hz] with w hw
    have hw' : A w ∈ sheet R B j c := hw
    exact (Subtype.val_injective.extend_apply l (b i a) w).trans
      ((congrArg Germ.value hw'.2).trans (congrArg (B j c) (hA w)))
  refine ⟨V, hV, h₀, hvu, L, agree z₀ (i, y₀) a (by rw [hA₀]; exact ⟨h₀', rfl⟩), ?_⟩
  intro y hy
  let z : ↥(π ⁻¹' V) := ⟨y, hy⟩
  obtain ⟨j, c, hj, he⟩ := (A z).represented
  have hyj : z.val ∈ W j.1 := (hA z) ▸ hs j hj
  exact ⟨j.1, c, hyj, agree z j c ⟨hj, he⟩⟩

/-- Local form of the smooth-target descent in §6. A selected germ is preserved,
and the pullback is still in the given family at *every* point. No scalar direct
image, fibre discs, generic rank computation or global π₁ comparison is required.
The last assertion only uses finiteness on the original base set. -/
theorem analytic_period_near_fibre [T2Space Y] [BaireSpace Y] [T35Space D] [Countable G]
    [IsManifold 𝓘(ℂ, M) ω X] [IsManifold 𝓘(ℂ, F) ω D] [FiniteDimensional ℂ F]
    (hπ : IsProperMap π) {y₀ : Y} (hk : FibreAssembly (π ⁻¹' {π y₀}))
    (hU : IsOpen U) (hx : π y₀ ∈ U) (hfib : ∀ t ∈ U, IsConnected (π ⁻¹' {t}))
    (hs : AnalyticSections M E π U) (period : X → P) (q : D → P)
    (ho : ∀ i, IsOpen (W i)) (cover : ∀ y, ∃ i, y ∈ W i)
    (hb : ∀ i a, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (b i a) (W i))
    (orbit : ∀ i y, y ∈ W i → ∀ d, q d = period (π y) ↔ ∃ a, d = b i a y)
    {H : Set (TangentBundle 𝓘(ℂ, F) D)} (hH : IsClosed H)
    (hhor : ∀ j c (v : TangentBundle 𝓘(ℂ, E) Y), v.proj ∈ W j →
      tangentMap 𝓘(ℂ, E) 𝓘(ℂ, F) (b j c) v ∈ H)
    (i : I) (a : G) (hi : y₀ ∈ W i) :
    ∃ V : Set X, IsOpen V ∧ π y₀ ∈ V ∧ V ⊆ U ∧ ∃ g : X → D,
      ContMDiffOn 𝓘(ℂ, M) 𝓘(ℂ, F) ω g V ∧ (∀ t ∈ V, q (g t) = period t) ∧
      g ∘ π =ᶠ[𝓝 y₀] b i a ∧ (∀ y ∈ π ⁻¹' V, ∃ j c, y ∈ W j ∧ g ∘ π =ᶠ[𝓝 y] b j c) ∧
      (∀ v : TangentBundle 𝓘(ℂ, M) X, v.proj ∈ V → tangentMap 𝓘(ℂ, M) 𝓘(ℂ, F) g v ∈ H) ∧
      ((∀ p, (U ∩ period ⁻¹' {p}).Finite) → ∀ d, (V ∩ g ⁻¹' {d}).Finite) := by
  obtain ⟨V, hV, h₀, hvu, L, hL₀, hloc⟩ := continue_near_fibre hπ hk (hU.mem_nhds hx) ho cover hb
    (fun j k c y hj hk' ↦ (orbit k y hk' _).mp ((orbit j y hj _).mpr ⟨c, rfl⟩)) i a hi
  have hL : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω L (π ⁻¹' V) := by
    intro y hy
    obtain ⟨j, c, hj, he⟩ := hloc y hy
    exact (((hb j c).contMDiffAt ((ho j).mem_nhds hj)).congr_of_eventuallyEq he).contMDiffWithinAt
  let r : C(↥(π ⁻¹' V), V) := ⟨V.restrictPreimage π, hπ.continuous.restrictPreimage⟩
  have hr : ∀ t, IsConnected (r ⁻¹' {t}) :=
    connected_restrict_fibre ⟨π, hπ.continuous⟩ hV (fun t ht ↦ hfib t (hvu ht))
  have hq : IsQuotientMap r := (hπ.isClosedMap.restrictPreimage V).isQuotientMap r.continuous
    (fun t ↦ (hr t).nonempty)
  let l : C(↥(π ⁻¹' V), D) := ⟨_, hL.continuousOn.domRestrict⟩
  have hlq (z) : q (l z) = period (r z).val := by
    obtain ⟨j, c, hj, he⟩ := hloc z.val z.property
    exact (orbit j z.val hj _).mpr ⟨c, he.self_of_nhds⟩
  have factor : Function.FactorsThrough l r := by
    refine factor_through_orbits r l q (fun t ↦ period t.val) hr hlq (fun z ↦ ?_)
    obtain ⟨j, hj⟩ := cover z.val
    apply (countable_range (fun c ↦ b j c z.val)).mono
    intro d hd
    obtain ⟨c, he⟩ := (orbit j z.val hj d).mp ((show q d = q (l z) from hd).trans (hlq z))
    exact ⟨c, he.symm⟩
  let f := hq.lift l factor
  let g := Function.extend Subtype.val f (fun _ ↦ L y₀)
  have hext (t : V) : g t.val = f t := Subtype.val_injective.extend_apply f _ t
  have hcont : ContinuousOn g V := continuousOn_iff_continuous_domRestrict.mpr
    (f.continuous.congr (fun t ↦ (hext t).symm))
  have eq : EqOn (g ∘ π) L (π ⁻¹' V) := by
    intro y hy
    let z : ↥(π ⁻¹' V) := ⟨y, hy⟩
    exact (hext (r z)).trans (DFunLike.congr_fun (hq.lift_comp l factor) z)
  have germ (y : Y) (hy : y ∈ π ⁻¹' V) : g ∘ π =ᶠ[𝓝 y] L :=
    ((hV.preimage hπ.continuous).eventually_mem hy).mono fun _ h ↦ eq h
  have hbase (t : X) (ht : t ∈ V) : q (g t) = period t := by
    obtain ⟨y, hy⟩ := (hfib t (hvu ht)).nonempty
    change π y = t at hy
    subst t
    exact (congrArg q (eq (show y ∈ π ⁻¹' V from ht))).trans (hlq ⟨y, ht⟩)
  have hs' : AnalyticSections M E π V := fun x hx' ↦ hs x (hvu hx')
  have above (v : TangentBundle 𝓘(ℂ, E) Y) (hv : π v.proj ∈ V) :
      tangentMap 𝓘(ℂ, E) 𝓘(ℂ, F) (g ∘ π) v ∈ H := by
    obtain ⟨j, c, hj, he⟩ := hloc v.proj hv
    rw [tangent_of_eq_near v ((germ v.proj hv).trans he)]
    exact hhor j c v hj
  obtain ⟨hg, hgh⟩ := hs'.horizontal_descent hπ.continuous hV hcont (hL.congr eq) hH above
  refine ⟨V, hV, h₀, hvu, g, hg, hbase, (germ _ h₀).trans hL₀, ?_, hgh, ?_⟩
  · intro y hy
    obtain ⟨j, c, hj, he⟩ := hloc y hy
    exact ⟨j, c, hj, (germ y hy).trans he⟩
  · intro hfin d
    apply (hfin (q d)).subset
    rintro t ⟨ht, hd⟩
    exact ⟨hvu ht, (hbase t ht).symm.trans (congrArg q (show g t = d from hd))⟩

/-- Transfer from `Z` across a common resolution `Y` to a smooth fixed
resolution or test space `X`. The original period map lives on `T`. In
particular, finiteness is asserted only on sets mapping injectively into `T`.
No topology of the quotient `P` or freeness of the action on `D` is assumed. -/
theorem ModificationCharts.period_from_common_resolution
    {Z T B : Type*} [TopologicalSpace Z] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B Z] [T2Space Y] [BaireSpace Y] [T35Space D]
    [Countable G] [Monoid G] [MulAction G D]
    [IsManifold 𝓘(ℂ, M) ω X] [IsManifold 𝓘(ℂ, E) ω Y]
    [IsManifold 𝓘(ℂ, F) ω D] [FiniteDimensional ℂ F]
    (hm : ModificationCharts M E π U) (hπ : IsProperMap π) {y₀ : Y}
    (hk : FibreAssembly (π ⁻¹' {π y₀})) (hU : IsOpen U) (hx : π y₀ ∈ U)
    (σ : Y → Z) (ρ : X → T) (p : Z → T) (square : ∀ y, p (σ y) = ρ (π y))
    (hσ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, B) ω σ) (period : T → P) (q : D → P)
    (orbit : ∀ d e, q d = q e ↔ ∃ a : G, d = a • e)
    (ha : ∀ a : G, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ω (fun d : D ↦ a • d))
    (W : I → Set Z) (f : I → Z → D) (ho : ∀ i, IsOpen (W i)) (cover : ∀ z, ∃ i, z ∈ W i)
    (hf : ∀ i, ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, F) ω (f i) (W i))
    (hq : ∀ i z, z ∈ W i → q (f i z) = period (p z))
    {H : Set (TangentBundle 𝓘(ℂ, F) D)} (hH : IsClosed H)
    (hinv : ∀ a : G, MapsTo (tangentMap 𝓘(ℂ, F) 𝓘(ℂ, F) (fun d : D ↦ a • d)) H H)
    (hhor : ∀ i (v : TangentBundle 𝓘(ℂ, B) Z), v.proj ∈ W i →
      tangentMap 𝓘(ℂ, B) 𝓘(ℂ, F) (f i) v ∈ H)
    (i : I) (hi : σ y₀ ∈ W i) :
    ∃ V : Set X, IsOpen V ∧ π y₀ ∈ V ∧ V ⊆ U ∧ ∃ g : X → D,
      ContMDiffOn 𝓘(ℂ, M) 𝓘(ℂ, F) ω g V ∧ (∀ t ∈ V, q (g t) = period (ρ t)) ∧
      g ∘ π =ᶠ[𝓝 y₀] f i ∘ σ ∧
      (∀ y ∈ π ⁻¹' V, ∃ j, ∃ a : G, σ y ∈ W j ∧ g ∘ π =ᶠ[𝓝 y] (fun z ↦ a • f j (σ z))) ∧
      (∀ v : TangentBundle 𝓘(ℂ, M) X, v.proj ∈ V → tangentMap 𝓘(ℂ, M) 𝓘(ℂ, F) g v ∈ H) ∧
      ((∀ p, (period ⁻¹' {p}).Finite) → ∀ S ⊆ V, InjOn ρ S → ∀ d, (S ∩ g ⁻¹' {d}).Finite) := by
  let b (j : I) (a : G) := (fun d : D ↦ a • d) ∘ f j ∘ σ
  have hb (j : I) (a : G) : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω (b j a) (σ ⁻¹' W j) :=
    (ha a).comp_contMDiffOn ((hf j).comp hσ.contMDiffOn (fun _ h ↦ h))
  have horb (j : I) (y : Y) (hy : y ∈ σ ⁻¹' W j) (d : D) :
      q d = (period ∘ ρ) (π y) ↔ ∃ a, d = b j a y := by
    rw [Function.comp_apply, ← square y, ← hq j (σ y) hy]
    exact orbit d (f j (σ y))
  have horizontal (j : I) (a : G) (v : TangentBundle 𝓘(ℂ, E) Y) (hv : v.proj ∈ σ ⁻¹' W j) :
      tangentMap 𝓘(ℂ, E) 𝓘(ℂ, F) (b j a) v ∈ H := by
    have df := ((hf j).contMDiffAt ((ho j).mem_nhds (show σ v.proj ∈ W j from hv))).mdifferentiableAt
      (by simp)
    have ds := (hσ v.proj).mdifferentiableAt (by simp)
    unfold b
    rw [tangentMap_comp_at v ((ha a _).mdifferentiableAt (by simp)) (df.comp _ ds)]
    apply hinv a
    rw [tangentMap_comp_at v df ds]
    exact hhor j _ hv
  obtain ⟨V, hV, h₀, hvu, g, hg, hgq, he, hl, hh, _⟩ := analytic_period_near_fibre hπ hk hU hx
    (hm.connected hπ) hm.sections (period ∘ ρ) q (fun j ↦ (ho j).preimage hσ.continuous)
    (fun y ↦ cover (σ y)) hb horb hH horizontal i 1 hi
  refine ⟨V, hV, h₀, hvu, g, hg, hgq, ?_, hl, hh, ?_⟩
  · exact he.mono fun z hz ↦ hz.trans (one_smul G (f i (σ z)))
  · intro hfin S hS hinj d
    exact finite_lift_fibres_on ρ S period q g hinj hfin (fun t ht ↦ hgq t (hS ht)) d

end Q478.Res
