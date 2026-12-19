import ResolutionGlue
import OAI.NumberTheory.Transcendence.Geo.An.Noetherian

/-!
# Scalar extension in the descent of §6

A dense Zariski open supplies a local holomorphic equation whose nonvanishing
locus is contained in that open. On a smooth target this gives the scalar
extension needed to transfer branches to the fixed resolution.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section
namespace Q478.Res.Glue

variable {K : Type} [Field K] {U X Y Z : Scheme.{0}} {n m : ℕ}

section Equation

/-- A *single* principal open in an affine chart meets every neighbourhood
of the specified complex point. The chart may be singular or reducible. -/
theorem equation_of_open {f : X ⟶ Sp K} [LocallyOfFiniteType f] {s : (Sp K).pt ℂ}
    {V : Set X} (ho : IsOpen V) (hd : Dense V) (x : f.An s) :
    ∃ h : f.An s → ℂ, HolAt h x ∧ (∃ᶠ z in 𝓝 x, h z ≠ 0) ∧
      ∀ᶠ z in 𝓝 x, h z ≠ 0 → z.val.support ∈ V := by
  obtain ⟨A, _, i, _, y, hy⟩ := x.val.exists_affine
  have : Nonempty ((Sp A).pt ℂ) := ⟨y⟩
  let c := i.ptOpenChart
  have hx : x.val ∈ c.target := i.ptOpenChart_target ▸ (show _ ∈ range i.pt from ⟨_, hy⟩)
  let q : f.An s → (Sp A).pt ℂ := c.symm ∘ Subtype.val
  have hq : HolAt q x := (c.symm_regAt hx).comp regAt_subtype_val
  have key : ∀ᶠ z in 𝓝 x, i (q z).support = z.val.support := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (c.open_target.mem_nhds hx)] with z hz
    exact congrArg Scheme.pt.support (c.right_inv hz)
  let D : Set (Sp A) := i ⁻¹' V
  have hn := LocallyOfFiniteType.isLocallyNoetherian (i ≫ f)
  have : AlgebraicGeometry.IsNoetherian (Sp A) := ⟨⟩
  have bas (z : D) : ∃ a : A, z.val ∈ PrimeSpectrum.basicOpen a ∧
      (PrimeSpectrum.basicOpen a).carrier ⊆ D := by
    obtain ⟨_, ⟨a, rfl⟩, hea, hsa⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open z.2
        (ho.preimage i.continuous)
    exact ⟨a, hea, hsa⟩
  choose a ha hb using bas
  obtain ⟨J, hJ⟩ := (TopologicalSpace.NoetherianSpace.isCompact D).elim_finite_subcover
    (fun j => (PrimeSpectrum.basicOpen (a j)).carrier) (fun j =>
      (PrimeSpectrum.basicOpen (a j)).isOpen) (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, ha _⟩)
  have hit : ∃ j : D, ∃ᶠ z in 𝓝 x, (q z).toRingHom (a j) ≠ 0 := by
    by_contra! h
    have ev := (eventually_all_finset J).mpr (fun j _ => h j)
    obtain ⟨z, hz, he, hz'⟩ := ((mem_closure_iff_frequently.mp
      (f.dense_anSupport_open s ho hd x)).and_eventually (key.and ev)).exists
    have hzD : (q z).support ∈ D := by
      change i (q z).support ∈ V
      rw [he]
      exact hz
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (hJ hzD)
    exact (Sp.complex_support_mem ..).mp hj' (hz' j hj)
  obtain ⟨j, hj⟩ := hit
  refine ⟨fun z => (q z).toRingHom (a j), (Sp.regAt_toRingHom_apply _ _).comp hq, hj, ?_⟩
  filter_upwards [key] with z hz he
  rw [← hz]
  exact hb j ((Sp.complex_support_mem ..).mpr he)

end Equation

section Smooth

variable {T : Type} [TopologicalSpace T] [Plots T] {x : T} {R : Set T}

/-- Removal in a local chart, without a choice of global dimension. -/
theorem hol_extension_of_equation (hx : HasDim x n) {h u : T → ℂ} {C : ℝ}
    (ha : HolAt h x) (hn : ∃ᶠ z in 𝓝 x, h z ≠ 0)
    (hr : ∀ᶠ z in 𝓝 x, h z ≠ 0 → z ∈ R)
    (hu : ∀ᶠ z in 𝓝 x, z ∈ R → ‖u z‖ ≤ C ∧ HolAt u z) :
    ∃ g : T → ℂ, HolAt g x ∧ ∀ᶠ z in 𝓝 x, z ∈ R → u z = g z := by
  obtain ⟨c, hc⟩ := hx
  have hcx := c.map_source hc
  have hinv := c.symm_regAt (k := .hol) hcx
  have hp : AnalyticAt ℂ (h ∘ c.symm) (c x) := by
    apply RegAt.analyticAt
    apply RegAt.comp _ hinv
    rwa [c.left_inv hc]
  have hf : ∃ᶠ w in 𝓝 (c x), (h ∘ c.symm) w ≠ 0 := by
    intro he
    apply hn
    filter_upwards [(c.continuousAt hc).eventually he, c.eventually_left_inv hc] with z hz hz'
    simpa only [Function.comp_apply, hz'] using hz
  have ht : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    simpa only [c.left_inv hc] using hinv.continuousAt.tendsto
  have he := (ht.eventually (hu.and hr)).and (c.open_target.eventually_mem hcx)
  obtain ⟨g, hg, eg⟩ := exists_analyticAt_of_bounded_off_zero (f := u ∘ c.symm) (C := C)
    (he.mono fun w hw hw' => (hw.1.1 (hw.1.2 hw')).1) hp hf
    (he.mono fun w hw hw' => ((hw.1.1 (hw.1.2 hw')).2.comp (c.symm_regAt hw.2)).analyticAt)
  refine ⟨g ∘ c, (holAt_iff.mpr hg).comp (c.regAt hc), ?_⟩
  filter_upwards [hu, c.open_source.eventually_mem hc] with z hz hzc hzR
  have hv : HolAt (u ∘ c.symm) (c z) := by
    apply RegAt.comp _ (c.symm_regAt (c.map_source hzc))
    rw [c.left_inv hzc]
    exact (hz hzR).2
  simpa only [Function.comp_apply, c.left_inv hzc] using (eg (c z) hv.continuousAt).symm

private theorem hol_of_ambient {e : T → Cn m} {u : T → ℂ} (he : HolAt e x)
    (hu : AmbientGerm ℂ e u x) : HolAt u x := by
  obtain ⟨v, hv, hv'⟩ := hu
  exact ((holAt_iff.mpr (contMDiffAt_iff_contDiffAt.mp hv).analyticAt).comp he).congr hv'.symm

/-- The local retraction of a holomorphic immersion converts intrinsic removal
on the smooth target into extension in the specified ambient coordinates. -/
theorem scalarRemovable_smooth {f : X ⟶ Sp K} [Smooth f] {s : (Sp K).pt ℂ}
    {V : Set X} (ho : IsOpen V) (hd : Dense V) {e : f.An s → Cn m}
    (he : ∀ z, HolImmersionAt e z) : ScalarRemovable e ((f.anSupport s) ⁻¹' V) := by
  intro x u C hu
  obtain ⟨p, hp, hn, hr⟩ := equation_of_open ho hd x
  obtain ⟨g, hg, eg⟩ := hol_extension_of_equation (R := (f.anSupport s) ⁻¹' V)
    (u := u) (C := C) (f.smoothAt x.val.support).hasDim_an hp hn hr
    (hu.mono fun z hz hz' => ⟨(hz hz').1, hol_of_ambient (he z).1 (hz hz').2⟩)
  obtain ⟨r, hr, er⟩ := (he x).exists_retract
  have heq : r (e x) = x := er.self_of_nhds
  have hv : HolAt (g ∘ r) (e x) := RegAt.comp (by rwa [heq]) hr
  refine ⟨g ∘ r, contMDiffAt_iff_contDiffAt.mpr hv.analyticAt.contDiffAt, ?_⟩
  filter_upwards [eg, er] with z hz hez hzr
  exact (hz hzr).trans (congrArg g hez.symm)

end Smooth
section Application

variable {f : X ⟶ Sp K} {i : U ⟶ X} [IsOpenImmersion i] {s : (Sp K).pt ℂ}
    {D F I P : Type*} [TopologicalSpace D] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ChartedSpace F D] {period : f.An s → P} {proj : D → P} {H : Set (TangentBundle 𝓘(ℂ, F) D)}

/-- In particular this applies to a smooth affine chart on the fixed resolution,
with no equation for the exceptional locus supplied by the caller. -/
theorem scalarRemovable_affine [Smooth f] (hi : DenseRange i)
    (t : X ⟶ 𝔸(Fin m; Sp K)) [IsImmersion t] (ht : t ≫ (𝔸(Fin m; Sp K) ↘ Sp K) = f) :
    ScalarRemovable (AffineSpace.anHomeomorph (Fin m) s ∘ t.an ht) (locus i f s) := by
  apply scalarRemovable_smooth i.isOpenEmbedding.isOpen_range hi
  intro z
  let a := AffineSpace.anHomeomorph (Fin m) s
  have h : HolImmersionAt a (t.an ht z) :=
    ⟨AffineSpace.regAt_anHomeomorph _, a.symm, AffineSpace.regAt_anHomeomorph_symm s _,
      .of_forall (fun _ => a.symm_apply_apply _)⟩
  exact h.comp (t.holImmersion_an ht z)

/-- The smooth-target descent input for §6, with the algebraic immersion as
coordinates. For a common refinement the resolving map here can be `c.right`. -/
theorem patch_over_smooth [Smooth f] {u : U ⟶ Sp K} {M : Resolution.Model u} {r : M.Y ⟶ X}
    (hr : M.Resolves i f r) (hi : DenseRange i)
    [ChartedSpace (Cn n) (M.π.An s)] (hc : Compatible (M.π.An s) n)
    (t : X ⟶ 𝔸(Fin m; Sp K)) [IsImmersion t] (ht : t ≫ (𝔸(Fin m; Sp K) ↘ Sp K) = f)
    {W : I → Set (M.π.An s)} {g : I → M.π.An s → D}
    (h : Lifts n F (period ∘ r.an hr.over) proj H W g) :
    ResolutionPatch (Cn n) F (AffineSpace.anHomeomorph (Fin m) s ∘ t.an ht)
      (locus i f s) (r.an hr.over) period proj H W g :=
  patch_of_resolves hr hi hc (affine_ambient inferInstance t ht) (scalarRemovable_affine hi t ht) h

end Application

/-! ## Removing a fixed denominator on a normal analytic germ -/

/-- A common denominator for all powers gives almost integrality in the
fraction field. There is no domain assumption on the ring of all functions. -/
theorem divide_powers {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] {d : A} (hd : d ≠ 0) (a : ℕ → A)
    (ha : ∀ n : ℕ, a n * d ^ n = d * a 1 ^ n) : ∃ b : A, b * d = a 1 := by
  let j := algebraMap A (FractionRing A)
  have inj := IsFractionRing.injective A (FractionRing A)
  have hj : j d ≠ 0 := fun h => hd (inj (h.trans (map_zero j).symm))
  have hint : IsAlmostIntegral A (j (a 1) / j d) := by
    refine ⟨d, mem_nonZeroDivisors_of_ne_zero hd, fun n => ⟨a n, ?_⟩⟩
    rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hj)]
    simpa only [map_mul, map_pow, j] using congrArg j (ha n)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint.isIntegral
  exact ⟨b, inj ((map_mul j b d).trans ((eq_div_iff hj).mp hb))⟩

section AmbientRing

variable {T : Type} [TopologicalSpace T] {x : T} {e : T → Cn m}

/-- Restriction to the actual underlying space. This kills precisely the
ambient analytic germs vanishing on its image germ. -/
def restrictGerm (he : ContinuousAt e x) : HolOs (e x) →+* Germ (𝓝 x) ℂ where
  toFun f := ↑(f.rep ∘ e)
  map_one' := by
    rw [← Germ.coe_one, Germ.coe_eq]
    have h := rep_holGerm (x := e x) (f := fun _ => (1 : ℂ)) regAt_const
    rw [holGerm_const, map_one] at h
    exact h.comp_tendsto he.tendsto
  map_zero' := by
    rw [← Germ.coe_zero, Germ.coe_eq]
    have h := rep_holGerm (x := e x) (f := fun _ => (0 : ℂ)) regAt_const
    rw [holGerm_const, map_zero] at h
    exact h.comp_tendsto he.tendsto
  map_add' f g := by
    rw [← Germ.coe_add, Germ.coe_eq]
    have h := rep_holGerm (f.holAt_rep.add g.holAt_rep)
    rw [holGerm_add f.holAt_rep g.holAt_rep, f.holGerm_rep, g.holGerm_rep] at h
    exact h.comp_tendsto he.tendsto
  map_mul' f g := by
    rw [← Germ.coe_mul, Germ.coe_eq]
    have h := rep_holGerm (f.holAt_rep.mul g.holAt_rep)
    rw [holGerm_mul f.holAt_rep g.holAt_rep, f.holGerm_rep, g.holGerm_rep] at h
    exact h.comp_tendsto he.tendsto

/-- The reduced analytic local ring in the chosen embedding. -/
def ambientRing (he : ContinuousAt e x) : Subring (Germ (𝓝 x) ℂ) :=
  (restrictGerm he).range

theorem noetherian_ambientRing (he : ContinuousAt e x) : IsNoetherianRing (ambientRing he) :=
  isNoetherianRing_of_surjective _ _ (restrictGerm he).rangeRestrict
    (restrictGerm he).rangeRestrict_surjective

private theorem mem_ambientRing (he : ContinuousAt e x) {v : Cn m → ℂ}
    (hv : AnalyticAt ℂ v (e x)) : (↑(v ∘ e) : Germ (𝓝 x) ℂ) ∈ ambientRing he :=
  ⟨holGerm (e x) v, Germ.coe_eq.mpr ((rep_holGerm (holAt_iff.mpr hv)).comp_tendsto he.tendsto)⟩

private theorem eq_on_closure {S : Set T} {v w : T → ℂ}
    (he : ∀ᶠ z in 𝓝 x, z ∈ S → v z = w z) (hd : x ∈ closure S)
    (hv : ContinuousAt v x) (hw : ContinuousAt w x) : v x = w x := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hd
  exact tendsto_nhds_unique_of_eventuallyEq (hv.tendsto.mono_left nhdsWithin_le_nhds)
    (hw.tendsto.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_iff.mpr he)

/-- On a normal image germ, a *single* analytic multiplier for all powers on a
locally dense subset suffices. The multiplier is allowed to vanish at `x`.
The values of `u` away from the prescribed regular open play no role. -/
theorem remove_denominator (he : Continuous e) [IsDomain (ambientRing (he.continuousAt (x := x)))]
    [IsIntegrallyClosed (ambientRing (he.continuousAt (x := x)))]
    {S R : Set T} {u : T → ℂ} (hd : ∀ᶠ z in 𝓝 x, z ∈ closure S)
    (hu : ∀ᶠ z in 𝓝 x, z ∈ R → ContinuousAt u z)
    {d : Cn m → ℂ} (had : AnalyticAt ℂ d (e x)) (hn : ∀ᶠ z in 𝓝 x, z ∈ S → d (e z) ≠ 0)
    (ha : ∀ k : ℕ, ∃ v : Cn m → ℂ, AnalyticAt ℂ v (e x) ∧
      ∀ᶠ z in 𝓝 x, z ∈ S → v (e z) = d (e z) * u z ^ k) :
    ∃ b : Cn m → ℂ, ContMDiffAt 𝓘(ℂ, Cn m) 𝓘(ℂ) ω b (e x) ∧
      ∀ᶠ z in 𝓝 x, z ∈ R → u z = b (e z) := by
  let A := ambientRing (he.continuousAt (x := x))
  have : IsNoetherianRing A := noetherian_ambientRing _
  choose v hv ev using ha
  let δ : A := ⟨↑(d ∘ e), mem_ambientRing he.continuousAt had⟩
  let a : ℕ → A := fun k => ⟨↑(v k ∘ e), mem_ambientRing he.continuousAt (hv k)⟩
  have hδ : δ ≠ 0 := by
    intro h
    have hz : (↑(d ∘ e) : Germ (𝓝 x) ℂ) = ↑(0 : T → ℂ) :=
      (congrArg Subtype.val h).trans Germ.coe_zero.symm
    obtain ⟨z, hz', heq, hne⟩ := ((mem_closure_iff_frequently.mp hd.self_of_nhds).and_eventually
      ((Germ.coe_eq.mp hz).and hn)).exists
    exact hne hz' heq
  have eq (k : ℕ) : a k * δ ^ k = δ * a 1 ^ k := by
    apply Subtype.ext
    change (↑(v k ∘ e) : Germ (𝓝 x) ℂ) * ↑(d ∘ e) ^ k = ↑(d ∘ e) * ↑(v 1 ∘ e) ^ k
    rw [← Germ.coe_pow, ← Germ.coe_mul, ← Germ.coe_pow, ← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [hd, (ev k).eventually_nhds, (ev 1).eventually_nhds,
      he.continuousAt.tendsto.eventually had.eventually_analyticAt,
      he.continuousAt.tendsto.eventually (hv k).eventually_analyticAt,
      he.continuousAt.tendsto.eventually (hv 1).eventually_analyticAt] with z hz hk h1 hd' hk' h1'
    refine eq_on_closure ?_ hz ((hk'.continuousAt.comp he.continuousAt).mul
      ((hd'.continuousAt.comp he.continuousAt).pow k))
        ((hd'.continuousAt.comp he.continuousAt).mul ((h1'.continuousAt.comp he.continuousAt).pow k))
    filter_upwards [hk, h1] with y hy hy' hys
    simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, hy hys, hy' hys, pow_one, mul_pow]
    ring
  obtain ⟨b, hb⟩ := divide_powers hδ a eq
  obtain ⟨g, hg⟩ : ∃ g, restrictGerm he.continuousAt g = b.val := b.property
  have hmul : (g.rep ∘ e) * (d ∘ e) =ᶠ[𝓝 x] v 1 ∘ e := by
    rw [← Germ.coe_eq, Germ.coe_mul]
    exact (congrArg (· * δ.val) hg).trans (congrArg Subtype.val hb)
  have hgeneric : ∀ᶠ z in 𝓝 x, z ∈ S → u z = g.rep (e z) := by
    filter_upwards [hmul, hn, ev 1] with z hz hne hz' hzs
    change g.rep (e z) * d (e z) = v 1 (e z) at hz
    rw [hz' hzs, pow_one, mul_comm] at hz
    exact (mul_left_cancel₀ (hne hzs) hz).symm
  refine ⟨g.rep, contMDiffAt_iff_contDiffAt.mpr g.holAt_rep.analyticAt.contDiffAt, ?_⟩
  filter_upwards [hd, hu, hgeneric.eventually_nhds,
    he.continuousAt.tendsto.eventually g.holAt_rep.eventually] with z hz hu' heq hg' hzr
  exact eq_on_closure (w := g.rep ∘ e) heq hz (hu' hzr) (hg'.continuousAt.comp he.continuousAt)

end AmbientRing

/-! ## Symmetric interpolation over a finite projection -/

section Interpolation

variable {d k : ℕ}

/-- Lagrange interpolation before division by the derivative of the monic
polynomial with roots `a i`. Permuting the sheets leaves it unchanged. -/
private def numerator (a v : Fin d → ℂ) (t : ℂ) : ℂ :=
  ∑ i, v i * ∏ j, if j = i then (1 : ℂ) else t - a j

private theorem numerator_perm (a v : Fin d → ℂ) (t : ℂ) (σ : Equiv.Perm (Fin d)) :
    numerator (a ∘ σ) (v ∘ σ) t = numerator a v t := by
  unfold numerator
  conv => rhs; rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => congrArg (v (σ i) * ·) ?_
  conv => rhs; rw [← Equiv.prod_comp σ]
  simp only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]

private theorem numerator_at (a v : Fin d → ℂ) (i : Fin d) :
    numerator a v (a i) = v i * ∏ j, if j = i then (1 : ℂ) else a i - a j := by
  unfold numerator
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hji]), mul_zero]
  · simp

private theorem numerator_one (a : Fin d → ℂ) (h : Function.Injective a) (i : Fin d) :
    numerator a (fun _ => 1) (a i) ≠ 0 := by
  rw [numerator_at, one_mul, Finset.prod_ne_zero_iff]
  intro j _
  split
  · exact one_ne_zero
  · exact sub_ne_zero.mpr (h.ne (Ne.symm ‹j ≠ i›))

private theorem numerator_bound {a v : Fin d → ℂ} {t : ℂ} {B C : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ B) (hv : ∀ i, ‖v i‖ ≤ C) (ht : ‖t‖ ≤ B) :
    ‖numerator a v t‖ ≤ d * (C * max 1 (B + B) ^ d) := by
  unfold numerator
  refine (norm_sum_le _ _).trans ?_
  have h (i : Fin d) : ‖v i * ∏ j, if j = i then (1 : ℂ) else t - a j‖ ≤
      C * max 1 (B + B) ^ d := by
    rw [norm_mul, norm_prod]
    refine mul_le_mul (hv i) ?_ (by positivity) ((norm_nonneg _).trans (hv i))
    calc
      _ ≤ ∏ _j : Fin d, max 1 (B + B) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j _
        split
        · simp
        · exact (norm_sub_le _ _).trans ((add_le_add ht (ha j)).trans (le_max_right ..))
      _ = _ := by simp
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private theorem numerator_analytic {a v : Cn k → Fin d → ℂ} {b : Cn k} {t : ℂ}
    (ha : ∀ i, AnalyticAt ℂ (fun z => a z i) b)
    (hv : ∀ i, AnalyticAt ℂ (fun z => v z i) b) :
    AnalyticAt ℂ (fun p : Cn k × ℂ => numerator (a p.1) (v p.1) p.2) (b,t) := by
  let w (i j : Fin d) (p : Cn k × ℂ) := if j = i then (1 : ℂ) else p.2 - a p.1 j
  have hf : AnalyticAt ℂ (fun p : Cn k × ℂ => p.1) (b,t) := analyticAt_fst
  have hw (i j : Fin d) : AnalyticAt ℂ (w i j) (b,t) := by
    unfold w
    by_cases h : j = i
    · simp only [h, ite_true]; exact analyticAt_const
    · simp only [h, ite_false]; exact analyticAt_snd.sub (AnalyticAt.comp (g := fun z => a z j) (ha j) hf)
  have h := Finset.analyticAt_sum (c := (b,t)) (f := fun i p => v p.1 i *
    (∏ j, w i j) p) Finset.univ (fun i _ => ((hv i).comp hf).mul
      (Finset.analyticAt_prod Finset.univ (fun j _ => hw i j)))
  exact h.congr (.of_forall fun p => by simp only [Finset.sum_apply, Finset.prod_apply, w, numerator])

end Interpolation

/-- Local data of a finite projection of the germ at `x`, off a hypersurface
of the base. `sep` separates the sheets. The enumeration can be discontinuous:
only the unordered sheets need local holomorphic parametrizations. All these
conditions concern the projection and the regular open, independently of the
scalar function to be extended. -/
structure FiniteProjection {T : Type} [TopologicalSpace T] (e : T → Cn m) (R : Set T)
    (x : T) (k d : ℕ) where
  base : Cn m → Cn k
  sep : Cn m → ℂ
  cut : Cn k → ℂ
  baseHol : AnalyticAt ℂ base (e x)
  sepHol : AnalyticAt ℂ sep (e x)
  cutHol : AnalyticAt ℂ cut (base (e x))
  dense : ∀ᶠ z in 𝓝 x, z ∈ closure {w | cut (base (e w)) ≠ 0}
  sheet : Cn k → Fin d → T
  shrink : ∀ W ∈ 𝓝 x, ∀ᶠ b in 𝓝 (base (e x)), cut b ≠ 0 → ∀ i, sheet b i ∈ W
  covers : ∀ᶠ z in 𝓝 x, cut (base (e z)) ≠ 0 → ∃ i, sheet (base (e z)) i = z
  regular : ∀ᶠ b in 𝓝 (base (e x)), cut b ≠ 0 →
    (∀ i, sheet b i ∈ R ∧ base (e (sheet b i)) = b) ∧
    Function.Injective (fun i => sep (e (sheet b i))) ∧
    ∃ ψ : Fin d → Cn k → T, (∀ i, ContinuousAt (ψ i) b ∧ AnalyticAt ℂ (e ∘ ψ i) b) ∧
      ∀ᶠ b' in 𝓝 b, ∃ σ : Equiv.Perm (Fin d), ∀ i, ψ i b' = sheet b' (σ i)

namespace FiniteProjection

variable {T : Type} [TopologicalSpace T] {x : T} {e : T → Cn m} {R : Set T} {k d : ℕ}
    (p : FiniteProjection e R x k d)

private def tracePoly (v : T → ℂ) (y : Cn k × ℂ) : ℂ :=
  numerator (fun i => p.sep (e (p.sheet y.1 i))) (v ∘ p.sheet y.1) y.2

private theorem tracePoly_analytic {v : T → ℂ} {b : Cn k}
    (hv : ∀ i, AmbientGerm ℂ e v (p.sheet b i))
    (hs : ∀ i, AnalyticAt ℂ p.sep (e (p.sheet b i)))
    (ψ : Fin d → Cn k → T) (hψ : ∀ i, ContinuousAt (ψ i) b ∧ AnalyticAt ℂ (e ∘ ψ i) b)
    (heq : ∀ᶠ b' in 𝓝 b, ∃ σ : Equiv.Perm (Fin d), ∀ i, ψ i b' = p.sheet b' (σ i))
    (t : ℂ) : AnalyticAt ℂ (p.tracePoly v) (b,t) := by
  obtain ⟨τ, hτ⟩ := heq.self_of_nhds
  have ha (i : Fin d) : AnalyticAt ℂ (fun y => p.sep (e (ψ i y))) b := by
    apply AnalyticAt.comp (g := p.sep) _ (hψ i).2
    rw [Function.comp_apply, hτ]
    exact hs _
  have hval (i : Fin d) : AnalyticAt ℂ (fun y => v (ψ i y)) b := by
    have h : AmbientGerm ℂ e v (ψ i b) := hτ i ▸ hv (τ i)
    obtain ⟨g, hg, eg⟩ := h
    exact ((contMDiffAt_iff_contDiffAt.mp hg).analyticAt.comp (f := e ∘ ψ i) (hψ i).2).congr
      (eg.symm.comp_tendsto (hψ i).1.tendsto)
  apply (numerator_analytic (a := fun y i => p.sep (e (ψ i y)))
    (v := fun y i => v (ψ i y)) ha hval).congr
  filter_upwards [(continuous_fst.continuousAt (x := (b,t))).tendsto.eventually heq] with y hy
  obtain ⟨σ, hσ⟩ := hy
  simp_rw [hσ]
  exact numerator_perm (fun i => p.sep (e (p.sheet y.1 i))) (v ∘ p.sheet y.1) y.2 σ

/-- The symmetric numerator is holomorphic in the base and an independent
variable. Extend it there first, then substitute the ambient coordinates. -/
private theorem extend_tracePoly (he : Continuous e) {v : T → ℂ} {C : ℝ}
    (hv : ∀ᶠ z in 𝓝 x, z ∈ R → ‖v z‖ ≤ C ∧ AmbientGerm ℂ e v z) :
    ∃ g : Cn m → ℂ, AnalyticAt ℂ g (e x) ∧
      ∀ᶠ z in 𝓝 x, p.cut (p.base (e z)) ≠ 0 →
        g (e z) = p.tracePoly v (p.base (e z), p.sep (e z)) := by
  let b := p.base (e x)
  let t := p.sep (e x)
  let B := ‖t‖ + 1
  have hB : ‖t‖ < B := lt_add_one _
  have hW : ∀ᶠ z in 𝓝 x, (z ∈ R → ‖v z‖ ≤ C ∧ AmbientGerm ℂ e v z) ∧
      AnalyticAt ℂ p.sep (e z) ∧ ‖p.sep (e z)‖ ≤ B := by
    refine hv.and ((he.continuousAt.tendsto.eventually p.sepHol.eventually_analyticAt).and ?_)
    exact ((p.sepHol.continuousAt.comp he.continuousAt).norm.tendsto.eventually
      (gt_mem_nhds hB)).mono (fun _ h => le_of_lt h)
  have ht : ∀ᶠ y in 𝓝 (b,t), p.cut y.1 ≠ 0 →
      ‖p.tracePoly v y‖ ≤ d * (C * max 1 (B + B) ^ d) ∧ AnalyticAt ℂ (p.tracePoly v) y := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually
      (p.regular.and (p.shrink _ hW)), continuous_snd.continuousAt.norm.tendsto.eventually
      (gt_mem_nhds hB)] with y hy hy' hne
    obtain ⟨hr, _, ψ, hψ, hψ'⟩ := hy.1 hne
    have hs := hy.2 hne
    exact ⟨numerator_bound (fun i => (hs i).2.2) (fun i => ((hs i).1 (hr i).1).1) (le_of_lt hy'),
      p.tracePoly_analytic (fun i => ((hs i).1 (hr i).1).2) (fun i => (hs i).2.1) ψ hψ hψ' y.2⟩
  have hp := (p.baseHol.prod p.sepHol).continuousAt.comp he.continuousAt
  have hn : ∃ᶠ y in 𝓝 (b,t), (p.cut ∘ Prod.fst) y ≠ 0 := by
    intro h
    apply mem_closure_iff_frequently.mp p.dense.self_of_nhds
    exact hp.tendsto.eventually h
  obtain ⟨g, hg, hge⟩ := exists_analyticAt_of_bounded_off_zero
    (f := p.tracePoly v) (h := p.cut ∘ Prod.fst) (x := (b,t))
    (C := d * (C * max 1 (B + B) ^ d)) (ht.mono fun y hy h => (hy h).1)
    (p.cutHol.comp (f := Prod.fst) analyticAt_fst) hn (ht.mono fun y hy h => (hy h).2)
  refine ⟨fun z => g (p.base z, p.sep z), hg.comp (f := fun z => (p.base z, p.sep z))
    (p.baseHol.prod p.sepHol), ?_⟩
  exact (hp.tendsto.eventually ht).mono fun z hz hne => hge _ (hz hne).2.continuousAt

/-- The denominator is obtained from the constant function one, so it is
independent of the bounded germ and of the exponent. -/
theorem common_denominator (he : Continuous e) :
    ∃ g : Cn m → ℂ, AnalyticAt ℂ g (e x) ∧
      (∀ᶠ z in 𝓝 x, p.cut (p.base (e z)) ≠ 0 → g (e z) ≠ 0) ∧
      ∀ (u : T → ℂ) (C : ℝ), (∀ᶠ z in 𝓝 x, z ∈ R → ‖u z‖ ≤ C ∧ AmbientGerm ℂ e u z) →
      ∃ v : Cn m → ℂ, AnalyticAt ℂ v (e x) ∧
        ∀ᶠ z in 𝓝 x, p.cut (p.base (e z)) ≠ 0 → v (e z) = g (e z) * u z := by
  obtain ⟨g, hg, eg⟩ := p.extend_tracePoly he (v := fun _ => 1) (C := 1)
    (.of_forall (fun _ _ => ⟨le_of_eq norm_one, fun _ => 1, contMDiffAt_const,
      .of_forall fun _ => rfl⟩))
  refine ⟨g, hg, ?_, ?_⟩
  · filter_upwards [eg, p.covers, (p.baseHol.continuousAt.comp he.continuousAt).tendsto.eventually
      p.regular] with z hz hcov hreg hne
    obtain ⟨i, hi⟩ := hcov hne
    rw [hz hne]
    have h := numerator_one _ (hreg hne).2.1 i
    simp only [Function.comp_apply, hi] at h
    exact h
  · intro u C hu
    obtain ⟨v, hv, ev⟩ := p.extend_tracePoly he hu
    refine ⟨v, hv, ?_⟩
    filter_upwards [eg, ev, p.covers] with z hz hz' hcov hne
    obtain ⟨i, hi⟩ := hcov hne
    rw [hz hne, hz' hne]
    let a := fun j => p.sep (e (p.sheet (p.base (e z)) j))
    have eq : numerator a (u ∘ p.sheet (p.base (e z))) (a i) =
        numerator a (fun _ => 1) (a i) * u (p.sheet (p.base (e z)) i) := by
      rw [numerator_at, numerator_at, one_mul, mul_comm]
      rfl
    have hai : a i = p.sep (e z) := congrArg (p.sep ∘ e) hi
    rw [hai, hi] at eq
    exact eq

include p in
/-- The local Riemann extension theorem under analytic normality and finite
projection data. The exceptional point may be singular. -/
theorem extend (he : Continuous e) [IsDomain (ambientRing (he.continuousAt (x := x)))]
    [IsIntegrallyClosed (ambientRing (he.continuousAt (x := x)))]
    {u : T → ℂ} {C : ℝ} (hu : ∀ᶠ z in 𝓝 x, z ∈ R → ‖u z‖ ≤ C ∧ AmbientGerm ℂ e u z) :
    ∃ b : Cn m → ℂ, ContMDiffAt 𝓘(ℂ, Cn m) 𝓘(ℂ) ω b (e x) ∧
      ∀ᶠ z in 𝓝 x, z ∈ R → u z = b (e z) := by
  obtain ⟨g, hg, hn, h⟩ := p.common_denominator he
  refine remove_denominator he p.dense ?_ hg hn ?_
  · filter_upwards [hu] with z hz hzr
    obtain ⟨v, hv, ev⟩ := (hz hzr).2
    exact (hv.continuousAt.comp he.continuousAt).congr ev.symm
  · intro n
    apply h (fun z => u z ^ n) (C ^ n)
    filter_upwards [hu] with z hz hzr
    obtain ⟨hb, v, hv, ev⟩ := hz hzr
    refine ⟨by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb n,
      fun w => v w ^ n, contMDiffAt_iff_contDiffAt.mpr
        ((contMDiffAt_iff_contDiffAt.mp hv).analyticAt.pow n).contDiffAt, ?_⟩
    exact ev.mono fun w hw => congrArg (· ^ n) hw

end FiniteProjection

/-- The extra geometric input at a singular point concerns only the embedded
analytic space, independently of any functions or period lifts. -/
def NormalProjectionAt {T : Type} [TopologicalSpace T] {e : T → Cn m} (he : Continuous e)
    (R : Set T) (x : T) : Prop :=
  IsDomain (ambientRing (he.continuousAt (x := x))) ∧
  IsIntegrallyClosed (ambientRing (he.continuousAt (x := x))) ∧
  ∃ k d, Nonempty (FiniteProjection e R x k d)

/-- Only points outside the regular open need projection data. -/
theorem scalarRemovable_normal {T : Type} [TopologicalSpace T] {e : T → Cn m}
    {R : Set T} (he : Continuous e) (h : ∀ x ∉ R, NormalProjectionAt he R x) :
    ScalarRemovable e R := by
  intro x u C hu
  by_cases hx : x ∈ R
  · obtain ⟨v, hv, hv'⟩ := (hu.self_of_nhds hx).2
    exact ⟨v, hv, hv'.mono fun _ hz _ => hz⟩
  obtain ⟨_, _, k, d, ⟨p⟩⟩ := h x hx
  exact p.extend he hu

end Q478.Res.Glue
