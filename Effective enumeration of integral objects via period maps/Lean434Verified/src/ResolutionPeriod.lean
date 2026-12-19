import ResolutionNormal
import PeriodComparison

/-!
# Period descent on a normal patch (§6)

Only loops coming from an individual fibre have to die in the resolution.
We thicken a section of the space of endpoint classes over that compact fibre.
The resulting neighbourhood works for all coverings at once. In particular
there is no need to choose conical neighbourhoods on the singular base.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Set hiding matrix
open Filter Topology
open scoped Manifold ContDiff

noncomputable section
namespace Q478.Res.Glue

section Topology

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

/-- A π₁-trivial map from a locally path connected, path connected space
has a continuous lift to the space of endpoint classes. -/
theorem lift_endpoints [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (f : C(X, Y)) (x : X) (h : ∀ γ, FundamentalGroup.map f x γ = 1) :
    ∃ s : X → Endpoint.Class (f x), Continuous s ∧ ∀ z, (s z).dest = f z := by
  let p (z : X) := PathConnectedSpace.somePath x z
  let s : X → Endpoint.Class (f x) := fun z ↦ ⟨f z, .mk ((p z).map f.continuous)⟩
  have unique (z : X) (δ : Path x z) :
      s z = ⟨f z, .mk (δ.map f.continuous)⟩ := by
    have e := h (FundamentalGroup.fromPath (.mk ((p z).trans δ.symm)))
    change Path.Homotopic.Quotient.mk (((p z).trans δ.symm).map f.continuous) =
      Path.Homotopic.Quotient.refl (f x) at e
    apply congrArg (Endpoint.Class.mk (f z))
    simpa [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.trans_assoc] using
      congrArg (fun q ↦ Path.Homotopic.Quotient.trans q (.mk (δ.map f.continuous))) e
  refine ⟨s, continuous_def.mpr ?_, fun _ ↦ rfl⟩
  intro S hS
  refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
  obtain ⟨V, hv, hyV, hs⟩ := hS (s y) hy
  apply mem_of_superset (pathComponentIn_mem_nhds ((hv.preimage f.continuous).mem_nhds
    (show y ∈ f ⁻¹' V from hyV)))
  rintro z ⟨δ, hδ⟩
  change s z ∈ S
  rw [unique z ((p y).trans δ)]
  exact hs ⟨δ.map f.continuous, hδ, by simp [s, Path.map_trans]⟩

/-- A compact, connected, locally path connected fibre with trivial image in π₁
has a *connected open* neighbourhood in the source on which all loops die.
The whole inverse image of a smaller base neighbourhood lies inside it. -/
theorem fibre_neighbourhood (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] [T2Space Y] {π : Y → X} (hp : IsProperMap π) {x : X}
    [LocallyPathConnectedSpace ↥(π ⁻¹' {x})] (hc : IsConnected (π ⁻¹' {x}))
    (h : VanishingLoops (π ⁻¹' {x})) {N : Set X} (hn : N ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ ∃ S : Set Y, IsOpen S ∧ IsConnected S ∧
      π ⁻¹' V ⊆ S ∧ S ⊆ π ⁻¹' N ∧ VanishingLoops S := by
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  let K := π ⁻¹' {x}
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hc
  let : PathConnectedSpace K := PathConnectedSpace.of_locallyPathConnectedSpace
  have sc (y : Y) : ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ SimplyConnectedSpace U := by
    obtain ⟨U, hu, hy, _, hU⟩ := contractible_chart_inside E y univ_mem
    exact ⟨U, hu, hy, inferInstance⟩
  obtain ⟨a, ha⟩ := h
  let j : C(K, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨s, hs, he⟩ := lift_endpoints j a ha
  let g := Function.extend (Subtype.val : K → Y) s (fun _ ↦ s a)
  have hg (z : K) : g z.val = s z := Subtype.val_injective.extend_apply _ _ z
  have cg : ContinuousOn g K := continuousOn_iff_continuous_domRestrict.mpr
    (hs.congr fun z ↦ (hg z).symm)
  obtain ⟨T, ht, hkt, t, ct, et, _⟩ := Endpoint.thicken sc
    (hp.isCompact_preimage isCompact_singleton) g cg (fun y hy ↦ by
      rw [show g y = s ⟨y, hy⟩ from hg ⟨y, hy⟩]; exact he ⟨y, hy⟩)
  let B := T ∩ π ⁻¹' interior N
  have hb : IsOpen B := ht.inter (isOpen_interior.preimage hp.continuous)
  have hkb : K ⊆ B := subset_inter hkt (preimage_mono
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hn)))
  let S := pathComponentIn B a.val
  have hsB : S ⊆ B := pathComponentIn_subset
  have hks : K ⊆ S := (isPathConnected_iff_pathConnectedSpace.mpr
    (inferInstance : PathConnectedSpace K)).subset_pathComponentIn a.property hkb
  have hso : IsOpen S := hb.pathComponentIn _
  obtain ⟨V, hv, hx, hvS⟩ := shrink_under_closed_map hp.isClosedMap hso hks
  let i : C(S, Y) := ⟨_, continuous_subtype_val⟩
  have hi (z : S) : i z ∈ T := (hsB z.property).1
  refine ⟨V ∩ interior N, hv.inter isOpen_interior, ⟨hx, mem_interior_iff_mem_nhds.mpr hn⟩,
    inter_subset_right.trans interior_subset, S, hso,
    (isPathConnected_pathComponentIn (hkb a.property)).isConnected,
    (preimage_mono inter_subset_left).trans hvS,
    hsB.trans (inter_subset_right.trans (preimage_mono interior_subset)),
    ⟨a, hks a.property⟩, ?_⟩
  exact Endpoint.map_eq_one sc i (t ∘ i) (ct.comp_continuous i.continuous hi)
    (fun z ↦ et _ (hi z)) _

/-- In the Takayama comparison only injectivity at one point of the fibre is used. -/
theorem vanishing_of_injective (π : C(Y, X)) {x : X} (a : ↥(π ⁻¹' {x}))
    (h : Function.Injective (FundamentalGroup.map π a.val)) : VanishingLoops (π ⁻¹' {x}) := by
  let : ContractibleSpace ↥({x} : Set X) := inferInstance
  exact ⟨a, LiftGerm.inclusion_loop π {x} a h⟩

end Topology

section Geometry

open Scheme.IdealSheafData

variable {K : Type} [Field K] {U X Y : Scheme.{0}}

/-- Local path connectivity of a smooth analytification, allowing the dimensions
of its components to vary. -/
theorem smooth_lpc (f : X ⟶ Sp K) [Smooth f] (s : (Sp K).pt ℂ) :
    LocallyPathConnectedSpace (f.An s) := by
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro x V hv hx
  obtain ⟨c, hc⟩ := (f.smoothAt x.val.support).hasDim_an (x := x)
  let e := c.toOpenPartialHomeomorph
  let : LocallyPathConnectedSpace e.target := e.open_target.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace e.source := e.toHomeomorphSourceTarget.symm.locallyPathConnectedSpace
  let i := (Subtype.val : e.source → f.An s)
  let y : e.source := ⟨x, hc⟩
  have hy : y ∈ i ⁻¹' V := hx
  have h := pathComponentIn_mem_nhds ((hv.preimage continuous_subtype_val).mem_nhds hy)
  apply mem_of_superset (e.open_source.isOpenMap_subtype_val.image_mem_nhds h)
  rintro _ ⟨z, ⟨p, hp⟩, rfl⟩
  exact ⟨p.map continuous_subtype_val, hp⟩

/-- Resolve the smooth locus and use the proper quotient topology. -/
theorem reduced_lpc [CharZero K] [AlgebraicGeometry.IsReduced X] (f : X ⟶ Sp K)
    [IsQuasiProjective f] (s : (Sp K).pt ℂ) : LocallyPathConnectedSpace (f.An s) := by
  have := IsQuasiProjective.locallyOfFiniteType f
  have : LocallyOfFinitePresentation f := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ‹_›
  have hd : DenseRange f.smoothLocus.ι := by
    unfold DenseRange
    rw [f.smoothLocus.range_ι]
    exact f.dense_smoothLocus_of_perfectField
  have hs : Smooth (f.smoothLocus.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  obtain ⟨M, r, hr, _⟩ := resolve_open f.smoothLocus.ι f hs hd
  obtain ⟨_, _, hp, hsur, _⟩ := analytic_resolution hr s hd
  have := smooth_lpc M.π s
  exact (hp.isClosedMap.isQuotientMap hp.continuous hsur).locallyPathConnectedSpace

/-- Nilpotents do not affect this property. In particular the scheme-theoretic
exceptional fibre need not be reduced. -/
theorem analytic_lpc [CharZero K] (f : X ⟶ Sp K) [IsQuasiProjective f]
    (s : (Sp K).pt ℂ) : LocallyPathConnectedSpace (f.An s) := by
  let i := (vanishingIdeal (⊤ : TopologicalSpace.Closeds X)).subschemeι
  have := IsProjective.of_isClosedImmersion i
  have := IsProjective.isQuasiProjective i
  have := reduced_lpc (i ≫ f) s
  have ran : Set.range i = univ := by
    unfold i
    rw [range_subschemeι, coe_support_vanishingIdeal]
    rfl
  have sur : Function.Surjective (i.an (s := s) (π' := f) rfl) := by
    rw [← Set.range_eq_univ, i.range_an_support, ran, preimage_univ]
  exact (isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨i.isEmbedding_an rfl, sur⟩).homeomorph.locallyPathConnectedSpace

/-- A geometric fibre of a projective morphism is projective over ℂ. -/
theorem projective_fibre_lpc (r : Y ⟶ X) [IsProjective r] (x : X.pt ℂ) :
    LocallyPathConnectedSpace (r.An x) := by
  have hx : x.hom.pt (Sp.pt (.id ℂ)) = x := by
    apply Scheme.pt.ext
    change (Sp.map (RingHom.id ℂ) ≫ x.hom : Sp ℂ ⟶ X) = x.hom
    rw [Sp.map_id, Category.id_comp]
  have := IsProjective.isQuasiProjective (pullback.snd r x.hom)
  have := analytic_lpc (pullback.snd r x.hom) (Sp.pt (.id ℂ))
  exact ((IsPullback.of_hasPullback r x.hom).anHomeomorph hx).locallyPathConnectedSpace

/-- Identify the fibre used in the covering argument with the complex points
of the scheme fibre. This works over every chosen complex point of the base. -/
theorem resolution_fibre_lpc {f : X ⟶ Sp K} {g : Y ⟶ Sp K} {s : (Sp K).pt ℂ}
    (r : Y ⟶ X) [IsProjective r] (w : r ≫ f = g) (x : f.An s) :
    LocallyPathConnectedSpace ↥(r.an w ⁻¹' {x}) := by
  let e : ↥(r.an w ⁻¹' {x}) ≃ₜ r.An x.val := {
    toFun := fun z ↦ ⟨z.val.val, congrArg Subtype.val (show r.an w z.val = x from z.property)⟩
    invFun := fun z ↦ ⟨⟨z.val, by rw [← w, Scheme.pt.pt_comp, z.property, x.property]⟩,
      Subtype.ext z.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have := projective_fibre_lpc r x.val
  exact e.symm.locallyPathConnectedSpace

end Geometry

section Descent

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {D F I G P : Type*} [TopologicalSpace D] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ChartedSpace F D] {n m : ℕ} [ChartedSpace (Cn n) Y] [T2Space Y]
    {e : X → Cn m} {R : Set X} {π : Y → X} {period : X → P} {q : D → P}
    {H : Set (TangentBundle 𝓘(ℂ, F) D)} {W : I → Set Y} {g : I → Y → D}

/-- The neighbourhood can be chosen before the covering, its cardinality and
its prescribed initial value are known. -/
theorem covering_near_fibre (n : ℕ) [ChartedSpace (Cn n) Y] (hp : IsProperMap π)
    {x : X} [LocallyPathConnectedSpace ↥(π ⁻¹' {x})] (hc : IsConnected (π ⁻¹' {x}))
    (hz : VanishingLoops (π ⁻¹' {x}))
    {N : Set X} (hn : N ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧
      ∀ {Z : Type*} [TopologicalSpace Z] {p : Z → Y}, IsCoveringMap p →
      ∀ z : ↥(π ⁻¹' V), ∀ d : Z, p d = z.val →
        ∃ A : C(↥(π ⁻¹' V), Z), A z = d ∧ ∀ w, p (A w) = w.val := by
  obtain ⟨V, hv, hx, hvn, S, hs, hcs, sub, _, a, ha⟩ :=
    fibre_neighbourhood (Cn n) hp hc hz hn
  let : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace (Cn n) Y
  let : LocallyPathConnectedSpace S := hs.locallyPathConnectedSpace
  let : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp
    (hs.isConnected_iff_isPathConnected.mp hcs)
  let i := ContinuousMap.inclusion sub
  let j : C(S, Y) := ⟨_, continuous_subtype_val⟩
  obtain ⟨s, cs, es⟩ := lift_endpoints j a ha
  have sc (y : Y) : ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ SimplyConnectedSpace U := by
    obtain ⟨U, hu, hy, _, hU⟩ := contractible_chart_inside (Cn n) y univ_mem
    exact ⟨U, hu, hy, inferInstance⟩
  refine ⟨V, hv, hx, hvn, ?_⟩
  intro Z _ p cov z d hd
  obtain ⟨A, ⟨hA, eq⟩, _⟩ := cov.existsUnique_continuousMap_lifts_of_range_le
    (f := j) (a₀ := i z) (e₀ := d) hd (by
      rintro _ ⟨γ, rfl⟩
      rw [Endpoint.map_eq_one sc j s cs es (i z) γ]
      exact Subgroup.one_mem _)
  exact ⟨A.comp i, hA, fun w ↦ congrFun eq (i w)⟩

variable [T35Space D] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ω D]
    [Group G] [Countable G] [MulAction G D]

/-- Propagate the period germs on the connected neighbourhood of the fibre,
then descend on a saturated neighbourhood. There is no condition on the
fundamental groups of neighbourhoods of `x` in the base. -/
theorem descend_near_fibre (h : ResolutionPatch (Cn n) F e R π period q H W g)
    (hfin : ∀ p, (period ⁻¹' {p}).Finite)
    (orbit : ∀ d d', q d = q d' ↔ ∃ a : G, d = a • d')
    (ha : ∀ a : G, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ω (fun d : D ↦ a • d))
    (hinv : ∀ a : G, MapsTo (tangentMap 𝓘(ℂ, F) 𝓘(ℂ, F) (fun d : D ↦ a • d)) H H)
    {x : X} [LocallyPathConnectedSpace ↥(π ⁻¹' {x})] (hz : VanishingLoops (π ⁻¹' {x}))
    {N : Set X} (hn : N ∈ 𝓝 x) :
    ∃ V : Set X, x ∈ V ∧ V ⊆ N ∧ ∃ l : X → D, PeriodChart (Cn n) F e π period q H V l ∧
      ∀ y ∈ π ⁻¹' V, ∃ i, ∃ a : G, y ∈ W i ∧ l ∘ π =ᶠ[𝓝 y] (fun z ↦ a • g i z) := by
  let : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (Cn n) Y
  have hc := h.normal.connected h.embed.continuous h.dense h.regular h.proper h.inverse h.inj h.dense_up x
  obtain ⟨V, hv, hx, hvn, S, hs, hcs, sub, _, hzero⟩ :=
    fibre_neighbourhood (Cn n) h.proper hc hz hn
  let b := fun j (a : G) (z : Y) ↦ a • g j z
  have hb : ∀ j a, ContMDiffOn 𝓘(ℂ, Cn n) 𝓘(ℂ, F) ω (b j a) (W j) := fun j a ↦
    (ha a).comp_contMDiffOn (h.branches j)
  have compat : ∀ j k a z, z ∈ W j → z ∈ W k → ∃ c, b j a z = b k c z := by
    intro j k a z hj hk
    apply (orbit _ _).mp
    exact ((orbit _ _).mpr ⟨a, rfl⟩).trans ((h.projects j z hj).trans (h.projects k z hk).symm)
  obtain ⟨L, hl⟩ := LiftGerm.continue_on_open hs hcs hzero h.opens h.covers hb compat
  obtain ⟨l, hchart, eq⟩ := h.descend hfin orbit ha hinv hv (L := L) (fun y hy ↦ hl y (sub hy))
  refine ⟨V, hx, hvn, l, hchart, ?_⟩
  intro y hy
  obtain ⟨j, a, hj, ha'⟩ := hl y (sub hy)
  exact ⟨j, a, hj, EventuallyEq.trans (((hv.preimage h.proper.continuous).eventually_mem hy).mono
    (fun _ hw ↦ eq hw)) ha'⟩

end Descent

section Normal

variable {K : Type} [Field K] {U X : Scheme.{0}} {f : X ⟶ Sp K} [LocallyOfFiniteType f]
    {i : U ⟶ X} [IsOpenImmersion i] {s : (Sp K).pt ℂ} {u : U ⟶ Sp K}
    {M : Resolution.Model u} {r : M.Y ⟶ X} {n m : ℕ}
    [ChartedSpace (Cn n) (M.π.An s)] {e : f.An s → Cn m}
    {D F I G P : Type*} [TopologicalSpace D] [T35Space D]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [ChartedSpace F D] [IsManifold 𝓘(ℂ, F) ω D] [Group G] [Countable G] [MulAction G D]
    {period : f.An s → P} {q : D → P} {H : Set (TangentBundle 𝓘(ℂ, F) D)}
    {W : I → Set (M.π.An s)} {g : I → M.π.An s → D}

/-- Normality and the finite projection data give scalar extension. The
projectivity of the resolution supplies local path connectivity of the fibre.
The topological input involves only loops in this fibre. -/
theorem normal_period_at (hr : M.Resolves i f r) (hi : DenseRange i)
    (hc : Compatible (M.π.An s) n) (he : Ambient e (locus i f s))
    (hn : ∀ x ∉ locus i f s, NormalProjectionAt he.embed.continuous (locus i f s) x)
    (h : Lifts n F (period ∘ r.an hr.over) q H W g)
    (hfin : ∀ p, (period ⁻¹' {p}).Finite)
    (orbit : ∀ d d', q d = q d' ↔ ∃ a : G, d = a • d')
    (ha : ∀ a : G, ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ω (fun d : D ↦ a • d))
    (hinv : ∀ a : G, MapsTo (tangentMap 𝓘(ℂ, F) 𝓘(ℂ, F) (fun d : D ↦ a • d)) H H)
    {x : f.An s} (hz : VanishingLoops (r.an hr.over ⁻¹' {x})) {N : Set (f.An s)} (hN : N ∈ 𝓝 x) :
    ∃ V : Set (f.An s), x ∈ V ∧ V ⊆ N ∧ ∃ l : f.An s → D,
      PeriodChart (Cn n) F e (r.an hr.over) period q H V l ∧
      ∀ y ∈ r.an hr.over ⁻¹' V, ∃ j, ∃ a : G, y ∈ W j ∧
        l ∘ r.an hr.over =ᶠ[𝓝 y] (fun z ↦ a • g j z) := by
  have := hr.projective
  have := IsQuasiProjective.isSeparated M.π
  have := resolution_fibre_lpc r hr.over x
  have patch := patch_of_resolves hr hi hc he (scalarRemovable_normal he.embed.continuous hn) h
  exact descend_near_fibre patch hfin orbit ha hinv hz hN

end Normal

/-! ## The full weight-one period domain -/

open Q478.Twelve.LegendreProduct.PolarizedOrbit

namespace WeightOneChart

variable {d : ℕ}

/-- Complex linear model for the Siegel chart. -/
def symmetric (d : ℕ) : Submodule ℂ (Coordinates d) where
  carrier := {Z | ∀ i j, Z i j = Z j i}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := by
    intro Z W hZ hW i j
    exact congrArg₂ (· + ·) (hZ i j) (hW i j)
  smul_mem' := by
    intro c Z hZ i j
    exact congrArg (c • ·) (hZ i j)

def coord (F : PeriodDomain d) : symmetric d := ⟨matrix F, matrix_symmetric F⟩

private theorem open_pos (d : ℕ) : IsOpen {Z : symmetric d | (imaginary Z.val).PosDef} := by
  let Q (p : symmetric d × (Fin d → ℝ)) := p.2 ⬝ᵥ (imaginary p.1.val).mulVec p.2
  have cq : Continuous Q := by
    simp only [Q, Matrix.mulVec, dotProduct, imaginary, Matrix.of_apply]
    have a (i j : Fin d) : Continuous (fun p : symmetric d × (Fin d → ℝ) ↦ (p.1.val i j).im) :=
      Complex.continuous_im.comp ((continuous_apply j).comp
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))
    have b (i : Fin d) : Continuous (fun p : symmetric d × (Fin d → ℝ) ↦ p.2 i) :=
      (continuous_apply i).comp continuous_snd
    exact continuous_finsetSum _ fun i _ ↦ (b i).mul (continuous_finsetSum _ fun j _ ↦
      (a i j).mul (b j))
  refine isOpen_iff_mem_nhds.mpr fun Z hZ ↦ ?_
  have hp : {Z} ×ˢ Metric.sphere (0 : Fin d → ℝ) 1 ⊆ {p | 0 < Q p} := by
    rintro ⟨W, u⟩ ⟨hw, hu⟩
    change W = Z at hw
    subst W
    have hn : u ≠ 0 := by
      intro h
      simp [h] at hu
    simpa [Q] using Matrix.PosDef.dotProduct_mulVec_pos hZ hn
  obtain ⟨U, V, ho, _, hU, hV, h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_lt continuous_const cq) hp
  refine mem_of_superset (ho.mem_nhds (hU (mem_singleton Z))) fun W hw ↦ ?_
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [imaginary, W.property j i]
  intro u hu
  have hn := norm_pos_iff.mpr hu
  have hm : NormedSpace.normalize u ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, NormedSpace.norm_normalize hu]
  have he : 0 < Q (W, NormedSpace.normalize u) := h ⟨hw, hV hm⟩
  rw [star_trivial, ← NormedSpace.norm_smul_normalize u, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact mul_pos hn (mul_pos hn he)

/-- The graph coordinates give one global open chart, in every genus. -/
theorem open_coord (d : ℕ) : IsOpenEmbedding (coord (d := d)) := by
  have h : IsEmbedding (matrix (n := d)) := .induced (matrix_injective d)
  refine ⟨IsEmbedding.of_comp (h.continuous.subtype_mk _) continuous_subtype_val h, ?_⟩
  have e : range (coord (d := d)) = {Z : symmetric d | (imaginary Z.val).PosDef} := by
    ext Z
    constructor
    · rintro ⟨F, rfl⟩
      exact matrix_posDef F
    · intro hZ
      exact ⟨ofSiegel ⟨Z.val, Z.property, hZ⟩, Subtype.ext (matrix_ofSiegel _)⟩
  rw [e]
  exact open_pos d

scoped instance inhabitedDomain (d : ℕ) : Nonempty (PeriodDomain d) :=
  ⟨diagonal (fun _ ↦ Classical.arbitrary _)⟩

scoped instance chart (d : ℕ) : ChartedSpace (symmetric d) (PeriodDomain d) :=
  (open_coord d).singletonChartedSpace

scoped instance manifold (d : ℕ) : IsManifold 𝓘(ℂ, symmetric d) ω (PeriodDomain d) :=
  (open_coord d).isManifold_singleton

scoped instance separated (d : ℕ) : T35Space (PeriodDomain d) := (open_coord d).isEmbedding.t35Space

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → PeriodDomain d} {x : E}

/-- Intrinsic holomorphic sections can be tested in the symmetric linear model. -/
theorem sections_coord : SectionsAt F x ↔ AnalyticAt ℂ (coord ∘ F) x := by
  rw [sections_iff_matrix]
  constructor
  · intro h
    have a : AnalyticAt ℂ (matrix ∘ F) x := AnalyticAt.pi fun i ↦ AnalyticAt.pi (h i)
    obtain ⟨p, hp⟩ := (symmetric d).subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have e : coord ∘ F = p.toContinuousLinearMap ∘ matrix ∘ F := by
      funext z
      exact (LinearMap.congr_fun hp (coord (F z))).symm
    rw [e]
    exact (p.toContinuousLinearMap.analyticAt _).comp a
  · intro h i j
    have a : AnalyticAt ℂ (matrix ∘ F) x := ((symmetric d).subtypeL.analyticAt _).comp h
    exact ((ContinuousLinearMap.proj j).analyticAt _).comp
      (((ContinuousLinearMap.proj i).analyticAt _).comp a)

private theorem inverse_analytic (P : PeriodDomain d) :
    ContMDiffAt 𝓘(ℂ, symmetric d) 𝓘(ℂ, symmetric d) ω
      ((open_coord d).toOpenPartialHomeomorph coord).symm (coord P) :=
  (contMDiffOn_isOpenEmbedding_symm (open_coord d)).contMDiffAt
    ((open_coord d).isOpen_range.mem_nhds (Set.mem_range_self P))

theorem sections_iff_contMDiffAt : SectionsAt F x ↔
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, symmetric d) ω F x := by
  rw [sections_coord]
  constructor
  · intro h
    have a : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, symmetric d) ω (coord ∘ F) x :=
      contMDiffAt_iff_contDiffAt.mpr h.contDiffAt
    apply ((inverse_analytic (F x)).comp x a).congr_of_eventuallyEq
    exact Eventually.of_forall fun y ↦ ((open_coord d).toOpenPartialHomeomorph_left_inv coord).symm
  · intro h
    have c : ContMDiff 𝓘(ℂ, symmetric d) 𝓘(ℂ, symmetric d) ω (coord (d := d)) :=
      contMDiff_isOpenEmbedding (open_coord d)
    exact (contMDiffAt_iff_contDiffAt.mp ((c _).comp x h)).analyticAt

/-- Holomorphicity of the actual change of marking follows from transport of
sections. No freeness of the action, nor any level structure, is used. -/
theorem translate (a : integralSp d) :
    ContMDiff 𝓘(ℂ, symmetric d) 𝓘(ℂ, symmetric d) ω (fun P : PeriodDomain d ↦ a • P) := by
  intro P
  have c : ContMDiff 𝓘(ℂ, symmetric d) 𝓘(ℂ, symmetric d) ω (coord (d := d)) :=
    contMDiff_isOpenEmbedding (open_coord d)
  have ha := (sections_iff_contMDiffAt.mpr (inverse_analytic P)).translate a
  apply ((sections_iff_contMDiffAt.mp ha).comp P (c P)).congr_of_eventuallyEq
  exact Eventually.of_forall fun Z ↦ congrArg (a • ·)
    ((open_coord d).toOpenPartialHomeomorph_left_inv coord).symm

/-- The input on a smooth resolution is local in both the source and the
marking. A chart can be any holomorphic coordinate map into a complex vector
space. The flag and the projection identity need only be given as germs. -/
def MarkedAt {T : Type} [TopologicalSpace T] [Plots T] (p : T → PeriodTarget d) (y : T) : Prop :=
  ∃ k, ∃ c : T → Cn k, HolAt c y ∧ ∃ F : Cn k → PeriodDomain d, SectionsAt F (c y) ∧
    ∀ᶠ z in 𝓝 y, quotient (F (c z)) = p z

theorem lifts_of_markings {T : Type} [TopologicalSpace T] [Plots T] {n : ℕ}
    [ChartedSpace (Cn n) T] (hc : Compatible T n) {p : T → PeriodTarget d}
    (h : ∀ y, MarkedAt p y) : ∃ (W : T → Set T) (g : T → T → PeriodDomain d),
      Lifts n (symmetric d) p quotient univ W g := by
  have charts (y : T) : ∃ U : Set T, ∃ f : T → PeriodDomain d, IsOpen U ∧ y ∈ U ∧
      ContMDiffOn 𝓘(ℂ, Cn n) 𝓘(ℂ, symmetric d) ω f U ∧ ∀ z ∈ U, quotient (f z) = p z := by
    obtain ⟨k, c, hcy, F, ha, he⟩ := h y
    have ev : ∀ᶠ z in 𝓝 y, HolAt c z := hcy.eventually
    have ev' := hcy.continuousAt.eventually (sections_coord.mp ha).eventually_analyticAt
    obtain ⟨U, hu, ho, hy⟩ := mem_nhds_iff.mp (ev.and (ev'.and he))
    refine ⟨U, F ∘ c, ho, hy, ?_, fun z hz ↦ (hu hz).2.2⟩
    intro z hz
    have a := sections_iff_contMDiffAt.mp (sections_coord.mpr (hu hz).2.1)
    exact (a.comp z (hc.contMDiffAt (compatible_cn k) (hu hz).1)).contMDiffWithinAt
  choose W g ho hy ha he using charts
  exact ⟨W, g, ho, fun y ↦ ⟨y, hy y⟩, ha, he, fun _ _ _ ↦ trivial⟩

end WeightOneChart

section ActualProjection

open WeightOneChart

variable {K : Type} [Field K] {U X : Scheme.{0}} {f : X ⟶ Sp K} [LocallyOfFiniteType f]
    {i : U ⟶ X} [IsOpenImmersion i] {s : (Sp K).pt ℂ} {u : U ⟶ Sp K}
    {M : Resolution.Model u} {r : M.Y ⟶ X} {n m d : ℕ}
    {e : f.An s → Cn m} {p : Cn m → PeriodTarget d}

/-- A singleton fibre over the common open requires no comparison theorem. -/
theorem loops_on_open (hr : M.Resolves i f r) (hi : DenseRange i)
    {x : f.An s} (hx : x ∈ locus i f s) : VanishingLoops (r.an hr.over ⁻¹' {x}) := by
  obtain ⟨_, _, hp, surj, inj, _⟩ := analytic_resolution hr s hi
  have : SimplyConnectedSpace ↥(r.an hr.over ⁻¹' {x}) :=
    simplyConnected_preimage_of_regular hp (inj.mono (preimage_mono (singleton_subset_iff.mpr hx)))
      (fun z _ ↦ surj z)
  obtain ⟨y, hy⟩ := surj x
  refine ⟨⟨y, hy⟩, fun γ ↦ ?_⟩
  rw [Subsingleton.elim γ 1, map_one]

/-- Descent to a possibly singular embedded base for the orbit projection of
the *full* polarized weight-one domain. Only exceptional fibres have a loop
condition. The conclusion uses ambient holomorphic sections of the Hodge
filtration, actual integral isometries at arrows, and isolated fibres. -/
theorem normal_flag_atlas (hr : M.Resolves i f r) (hi : DenseRange i)
    (hd : ∀ z, u.rdim z = n) (he : Ambient e (locus i f s))
    (hn : ∀ x ∉ locus i f s, NormalProjectionAt he.embed.continuous (locus i f s) x)
    (hz : ∀ x ∉ locus i f s, VanishingLoops (r.an hr.over ⁻¹' {x}))
    (hf : ∀ P, {z ∈ range e | p z = P}.Finite)
    (h : ∀ y, MarkedAt ((p ∘ e) ∘ r.an hr.over) y) :
    FiniteFlagAtlas (range e) p := by
  obtain ⟨_chart, hc, _⟩ := model_charts M s hd
  obtain ⟨W, g, hg⟩ := lifts_of_markings hc h
  have fin (P : PeriodTarget d) : ((p ∘ e) ⁻¹' {P}).Finite :=
    ((hf P).preimage he.embed.injective.injOn).subset fun z hZ ↦ ⟨mem_range_self _, hZ⟩
  have orbit (F G : PeriodDomain d) : quotient F = quotient G ↔ ∃ a : integralSp d, F = a • G :=
    quotient_eq_iff.trans (exists_congr fun _ ↦ eq_comm)
  refine ⟨flagAtlas_iff.mpr ?_, hf, fun C P ↦
    ⟨C.finite_fiber hf P, (C.finite_fiber hf P).isDiscrete⟩, fun C ↦ C.isolated hf⟩
  rintro _ ⟨x, rfl⟩
  have hzero : VanishingLoops (r.an hr.over ⁻¹' {x}) := by
    by_cases hx : x ∈ locus i f s
    · exact loops_on_open hr hi hx
    · exact hz x hx
  obtain ⟨V, hx, _, l, hl, _⟩ := normal_period_at hr hi hc he hn hg fin orbit
    WeightOneChart.translate (fun _ _ _ ↦ trivial) hzero univ_mem
  obtain ⟨F, ha, heq⟩ := hl.analytic x hx
  refine ⟨F, sections_iff_contMDiffAt.mpr ha, eventually_nhdsWithin_iff.mp ?_⟩
  rw [← he.embed.map_nhds_eq]
  apply eventually_map.mpr
  filter_upwards [heq, hl.isOpen.eventually_mem hx] with z hz' hzV
  exact (hl.projects z hzV).symm.trans (congrArg quotient hz')

/-- A comparison as in Takayama at just one point of each exceptional fibre
suffices. Neither local conical structure nor a covering hypothesis on any
neighbourhood of the base is needed. -/
theorem takayama_flag_atlas (hr : M.Resolves i f r) (hi : DenseRange i)
    (hd : ∀ z, u.rdim z = n) (he : Ambient e (locus i f s))
    (hn : ∀ x ∉ locus i f s, NormalProjectionAt he.embed.continuous (locus i f s) x)
    (ht : ∀ x ∉ locus i f s, ∃ y : ↥(r.an hr.over ⁻¹' {x}),
      Function.Injective (FundamentalGroup.map
        (⟨r.an hr.over, r.continuous_an hr.over⟩ : C(M.π.An s, f.An s)) y.val))
    (hf : ∀ P, {z ∈ range e | p z = P}.Finite)
    (h : ∀ y, MarkedAt ((p ∘ e) ∘ r.an hr.over) y) :
    FiniteFlagAtlas (range e) p := by
  apply normal_flag_atlas hr hi hd he hn _ hf h
  intro x hx
  obtain ⟨y, hy⟩ := ht x hx
  exact vanishing_of_injective ⟨r.an hr.over, r.continuous_an hr.over⟩ y hy

end ActualProjection

/-! ## The covering formulation of the fibre criterion -/

section Coverings

open Endpoint
open scoped Function

universe v
variable {Y : Type v} [TopologicalSpace Y]

/-- The endpoint map is a genuine covering, including over the components
not containing the origin, where it has empty sheets. -/
theorem endpoint_covering [LocallyPathConnectedSpace Y]
    (sc : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V) (o : Y) :
    IsCoveringMap (Class.dest : Class o → Y) := by
  intro y
  obtain ⟨V, hv, hy, hs⟩ := sc y
  let I := Path.Homotopic.Quotient o y
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  let U (i : I) := sheet (Class.mk y i) V
  have joined {z : Y} (hz : z ∈ V) : JoinedIn V y z :=
    (isPathConnected_iff_pathConnectedSpace.mpr (inferInstance : PathConnectedSpace V)).joinedIn y hy z hz
  have exhaustive : (Class.dest : Class o → Y) ⁻¹' V ⊆ ⋃ i, U i := by
    intro p hp
    obtain ⟨γ, hγ⟩ := joined hp
    exact mem_iUnion.mpr ⟨p.route.trans (.mk γ.symm), γ, hγ, by simp⟩
  cases isEmpty_or_nonempty I with
  | inl h =>
    apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
    refine .of_preimage_eq_empty _ (hv.mem_nhds hy) (eq_empty_of_subset_empty ?_)
    simpa using exhaustive
  | inr h =>
    have surj (i : I) : SurjOn Class.dest (U i) V := by
      intro z hz
      obtain ⟨γ, hγ⟩ := joined hz
      exact ⟨⟨z, i.trans (.mk γ)⟩, ⟨γ, hγ, rfl⟩, rfl⟩
    have disj : Pairwise (Disjoint on U) := by
      intro i j hij
      apply disjoint_left.mpr
      rintro p ⟨γ, hγ, he⟩ ⟨δ, hδ, hf⟩
      have mem (k : I) (α : Path y p.dest) (ha : ∀ t, α t ∈ V)
          (e : p.route = k.trans (.mk α)) : Class.mk y k ∈ sheet p V :=
        ⟨α.symm, fun t ↦ ha _, by simp [e]⟩
      have eq := sheet_inj p hs (mem i γ hγ he) (mem j δ hδ hf) rfl
      exact hij (eq_of_heq (Class.mk.inj eq).2)
    have op (i : I) {W : Set Y} (hw : W ⊆ V) :
        IsOpen W ↔ IsOpen (Class.dest ⁻¹' W ∩ U i) := by
      refine ⟨fun hW ↦ (hW.preimage continuous_dest).inter (sheet_open _ hv), fun hW ↦ ?_⟩
      have eq : Class.dest '' (Class.dest ⁻¹' W ∩ U i) = W := by
        apply subset_antisymm
        · rintro _ ⟨z, hz, rfl⟩
          exact hz.1
        · intro z hz
          obtain ⟨p, hp, rfl⟩ := surj i (hw hz)
          exact ⟨p, ⟨hz, hp⟩, rfl⟩
      exact eq ▸ open_dest _ hW
    have : Nonempty (Y → Class o) := ⟨fun _ ↦ ⟨o, .refl o⟩⟩
    exact IsEvenlyCovered.to_isEvenlyCovered_preimage (.of_trivialization
      (t := hv.trivializationDiscrete (f := (Class.dest : Class o → Y)) U V op
        (fun _ ↦ sheet_inj _ hs) surj disj exhaustive) hy)

/-- Only the restriction to the fibre is tested. In particular the sections
are not assumed to be defined on any neighbourhood. -/
def SplitsCovers (K : Set Y) : Prop :=
  ∀ {Z : Type v} [TopologicalSpace Z] {p : Z → Y}, IsCoveringMap p →
    ∀ a : K, ∀ b : Z, p b = a.val → ∃ A : C(K, Z), A a = b ∧ ∀ w, p (A w) = w.val

/-- A test by coverings of the entire smooth source is equivalent to the
trivial image of the fibre group. The reverse implication uses the covering
of endpoint classes, which need not have finite degree. -/
theorem vanishing_iff_splits [LocallyPathConnectedSpace Y]
    (sc : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V)
    {K : Set Y} [LocallyPathConnectedSpace K] [PathConnectedSpace K] :
    VanishingLoops K ↔ SplitsCovers K := by
  let j : C(K, Y) := ⟨_, continuous_subtype_val⟩
  constructor
  · rintro ⟨a, ha⟩ Z _ p cov z d hd
    obtain ⟨s, cs, es⟩ := lift_endpoints j a ha
    obtain ⟨A, ⟨hA, eq⟩, _⟩ := cov.existsUnique_continuousMap_lifts_of_range_le
      (f := j) (a₀ := z) (e₀ := d) hd (by
        rintro _ ⟨γ, rfl⟩
        rw [Endpoint.map_eq_one sc j s cs es z γ]
        exact Subgroup.one_mem _)
    exact ⟨A, hA, fun w ↦ congrFun eq w⟩
  · intro h
    let a := Classical.arbitrary K
    obtain ⟨s, _, he⟩ := h (endpoint_covering sc a.val) a ⟨a.val, .refl a.val⟩ rfl
    exact ⟨a, Endpoint.map_eq_one sc j s s.continuous he a⟩

end Coverings

end Q478.Res.Glue
