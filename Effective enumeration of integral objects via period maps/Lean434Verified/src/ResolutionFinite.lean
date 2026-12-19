import ResolutionTransfer
import PeriodDifferential

/-!
# The positive-dimensional branch of §6 for isolated singularities

Only the singular *closed* points of the atlas need be finite. On the node we
use its own smooth locus intersected with the inverse image of the smooth atlas.
The strict transform is formed inside the inverse image of the closed node in
the fixed resolution. No finiteness is required on exceptional fibres.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Res.Glue Positive.ResolutionGerms

namespace Positive.ResolutionFinite

variable {K : Type} [Field K] {A X R : Scheme.{0}}

/-- A positive-dimensional closed irreducible node cannot be supported by the
finite set of singular closed points. The Jacobson argument is over the ground
field and does not require rationality of those points. -/
theorem dense_node_open [CharZero K] (j : X ⟶ A) [IsClosedImmersion j] [IsIntegral X]
    (π : A ⟶ Sp K) [LocallyOfFinitePresentation π]
    (hdim : 0 < topologicalKrullDim X)
    (hfin : (closedPoints A \ (π.smoothLocus : Set A)).Finite) :
    ∃ U : X.Opens, (U : Set X) = {x | (j ≫ π).SmoothAt x ∧ j x ∈ π.smoothLocus} ∧
      Smooth (U.ι ≫ j ≫ π) ∧ DenseRange U.ι := by
  have := LocallyOfFiniteType.jacobsonSpace (j ≫ π)
  let B := j ⁻¹ᵁ π.smoothLocus
  have hd : Dense (B : Set X) := by
    apply B.isOpen.dense
    by_contra h
    have hf : (closedPoints X).Finite := by
      apply (hfin.preimage j.isClosedEmbedding.injective.injOn).subset
      intro x hx
      rw [← j.isClosedEmbedding.preimage_closedPoints] at hx
      exact ⟨hx, fun hmem ↦ h ⟨x, hmem⟩⟩
    have := JacobsonSpace.discreteTopology hf
    exact hdim.not_ge (topologicalKrullDim_zero_of_discreteTopology X)
  have : LocallyOfFinitePresentation (j ≫ π) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let U := (j ≫ π).smoothLocus ⊓ B
  refine ⟨U, ?_, ?_, ?_⟩
  · ext x
    exact and_congr (Scheme.Hom.mem_smoothLocus.trans
      ⟨fun h ↦ ⟨(j ≫ π).fpAt x, h⟩, fun h ↦ h.2⟩) Iff.rfl
  · rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property.1
  · unfold DenseRange
    rw [U.range_ι]
    exact (j ≫ π).dense_smoothLocus_of_perfectField.inter_of_isOpen_right hd B.isOpen

/-- Lift a smooth node open to the fixed resolution, then resolve its reduced
closure inside the closed inverse image of the node. The resulting comparison
map and the entire isomorphism open over the node are part of the conclusion. -/
theorem resolve_node_open [CharZero K] (j : X ⟶ A) [IsClosedImmersion j]
    (π : A ⟶ Sp K) [LocallyOfFinitePresentation π]
    {P : Resolution.Model (π.smoothLocus.ι ≫ π)} {p : P.Y ⟶ A}
    (hp : P.Resolves π.smoothLocus.ι π p) (U : X.Opens)
    (hu : ∀ x ∈ U, j x ∈ π.smoothLocus) (hs : Smooth (U.ι ≫ j ≫ π)) :
    ∃ (N : Resolution.Model (U.ι ≫ j ≫ π)) (q : N.Y ⟶ X) (b : N.Y ⟶ P.Y),
      N.Resolves U.ι (j ≫ π) q ∧ b ≫ p = q ≫ j ∧ b ≫ P.π = N.π := by
  have := hp.projective
  have hsub : range (U.ι ≫ j) ⊆ range π.smoothLocus.ι := by
    rw [π.smoothLocus.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hu _ x.property
  let k := IsOpenImmersion.lift π.smoothLocus.ι (U.ι ≫ j) hsub
  have sq : IsPullback (k ≫ P.j) (𝟙 _) p (U.ι ≫ j) := by
    have h := (IsPullback.id_vert k).paste_horiz hp.isPullback
    rwa [show k ≫ π.smoothLocus.ι = U.ι ≫ j from IsOpenImmersion.lift_fac ..] at h
  let g := pullback.lift U.ι (k ≫ P.j) (by rw [sq.w, Category.id_comp])
  have cart : IsPullback g (𝟙 _) (pullback.fst j p) U.ι := by
    refine IsPullback.of_right ?_ (by rw [Category.id_comp]; exact pullback.lift_fst ..)
      (IsPullback.of_hasPullback j p).flip
    rw [show g ≫ pullback.snd j p = k ≫ P.j from pullback.lift_snd ..]
    exact sq
  have : IsOpenImmersion g := MorphismProperty.of_isPullback cart.flip inferInstance
  have := IsProjective.of_isClosedImmersion (pullback.snd j p)
  have := IsProjective.isQuasiProjective (pullback.snd j p)
  have eg : g ≫ pullback.snd j p ≫ P.π = U.ι ≫ j ≫ π := by
    rw [← hp.over, ← Category.assoc (pullback.snd j p), ← pullback.condition,
      Category.assoc, ← Category.assoc, cart.w, Category.id_comp]
  obtain ⟨_, _, N, c, _, _, r⟩ := resolve_reduced_closure g (pullback.snd j p ≫ P.π) eg hs
  have := r.projective
  let t := c ≫ g.imageι
  have comm : (t ≫ pullback.snd j p) ≫ p = (t ≫ pullback.fst j p) ≫ j := by
    rw [Category.assoc t _ p, Category.assoc t _ j, pullback.condition]
  have hb : (t ≫ pullback.snd j p) ≫ P.π = N.π := by rw [Category.assoc]; exact r.over
  refine ⟨N, t ≫ pullback.fst j p, t ≫ pullback.snd j p, ?_, comm, hb⟩
  have pre : range g = pullback.fst j p ⁻¹' range U.ι := by
    simpa using Scheme.image_preimage_eq_of_isPullback cart.flip Set.univ
  refine N.resolves_of ?_ ?_ ?_
  · rw [← Category.assoc (t ≫ pullback.fst j p) j π, ← comm,
      Category.assoc (t ≫ pullback.snd j p) p π, hp.over, hb]
  · rw [← Category.assoc, show N.j ≫ t = g from r.comm, cart.w, Category.id_comp]
  · rw [← r.preimage, pre]
    exact Subset.rfl

variable {s : (Sp K).pt ℂ}

/-- Finiteness is inherited on the full inverse image of the node open. The
only fibre hypothesis is on the original atlas, before either resolution. -/
theorem finite_period_on_node {D : Type*} (j : X ⟶ A) [IsClosedImmersion j]
    {π : A ⟶ Sp K} [LocallyOfFiniteType π] {U : X.Opens}
    {N : Resolution.Model (U.ι ≫ j ≫ π)} {q : N.Y ⟶ X}
    (hq : N.Resolves U.ι (j ≫ π) q) (hd : DenseRange U.ι)
    (period : π.An s → D) (hf : ∀ d, (period ⁻¹' {d}).Finite) :
    let W := q.an hq.over ⁻¹' locus U.ι (j ≫ π) s
    let obs := period ∘ j.an (π' := π) rfl ∘ q.an hq.over
    IsOpen W ∧ Dense W ∧ ∀ d, (W ∩ obs ⁻¹' {d}).Finite ∧ _root_.IsDiscrete (W ∩ obs ⁻¹' {d}) := by
  intro W obs
  have := IsQuasiProjective.isSeparated N.π
  obtain ⟨ho, _, _, _, hi, hw⟩ := analytic_resolution hq s hd
  refine ⟨ho.preimage (q.continuous_an hq.over), hw, fun d ↦ ?_⟩
  have fin : (W ∩ obs ⁻¹' {d}).Finite := by
    have hj := (j.isClosedEmbedding_an (s := s) (π' := π) rfl).injective
    apply Set.Finite.of_finite_image (f := q.an hq.over) _ (hi.mono inter_subset_left)
    apply ((hf d).preimage hj.injOn).subset
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  exact ⟨fin, fin.isDiscrete⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {M : Model V}
  {ρ : R ⟶ Sp K} {obs : ρ.An s → Set (Fil V)} {W : Set (ρ.An s)}

/-- Local representatives on the entire modification, with a single common
open of finite period fibres. -/
structure GenericPeriod (M : Model V) (obs : ρ.An s → Set (Fil V)) (W : Set (ρ.An s)) : Prop where
  lifts : LocalLifts M obs
  isOpen : IsOpen W
  dense : Dense W
  fibres : ∀ d, (W ∩ obs ⁻¹' {d}).Finite ∧ _root_.IsDiscrete (W ∩ obs ⁻¹' {d})

/-- The §6 construction for a positive-dimensional reduced irreducible closed
node. It requires neither lifts on the node nor a specified dense node open.
The fixed resolution is used only through its isomorphism over the smooth locus
and its horizontal representatives; no rank condition is imposed on it. -/
theorem isolated_node [CharZero K] (j : X ⟶ A) [IsClosedImmersion j] [IsIntegral X]
    {π : A ⟶ Sp K} [LocallyOfFinitePresentation π]
    {P : Resolution.Model (π.smoothLocus.ι ≫ π)} {p : P.Y ⟶ A}
    (hp : P.Resolves π.smoothLocus.ι π p) (hdim : 0 < topologicalKrullDim X)
    (hfin : (closedPoints A \ (π.smoothLocus : Set A)).Finite)
    {period : π.An s → Set (Fil V)} (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (hl : LocalLifts M (period ∘ p.an hp.over)) :
    ∃ (U : X.Opens) (N : Resolution.Model (U.ι ≫ j ≫ π)) (q : N.Y ⟶ X) (b : N.Y ⟶ P.Y)
      (hq : N.Resolves U.ι (j ≫ π) q),
      (U : Set X) = {x | (j ≫ π).SmoothAt x ∧ j x ∈ π.smoothLocus} ∧
      DenseRange U.ι ∧ Surjective q ∧ b ≫ p = q ≫ j ∧
      GenericPeriod M (period ∘ j.an (π' := π) rfl ∘ q.an hq.over)
        (q.an hq.over ⁻¹' locus U.ι (j ≫ π) s) := by
  obtain ⟨U, he, hs, hd⟩ := dense_node_open j π hdim hfin
  have hu : ∀ x ∈ U, j x ∈ π.smoothLocus := by
    intro x hx
    change x ∈ (U : Set X) at hx
    rw [he] at hx
    exact hx.2
  obtain ⟨N, q, b, hq, comm, hb⟩ := resolve_node_open j π hp U hu hs
  have eq : p.an (s := s) hp.over ∘ b.an hb = j.an (π' := π) rfl ∘ q.an hq.over := by
    funext x
    apply Subtype.ext
    change p.pt (b.pt x.val) = j.pt (q.pt x.val)
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, comm]
  have lifts := hl.pull_along b hb
  rw [Function.comp_assoc, eq] at lifts
  obtain ⟨ho, hw, hF⟩ := finite_period_on_node j hq hd period hf
  exact ⟨U, N, q, b, hq, he, hd, surjective_of_resolves hq hd, comm, lifts, ho, hw, hF⟩

/-- Every choice of connected horizontal branch has finite discrete flag fibres
on the same open. In particular one can shrink the patch inside that open. -/
theorem GenericPeriod.patch_fibres [T1Space (ρ.An s)] (h : GenericPeriod M obs W)
    (i : Patch M obs) (d : Flag M) :
    ((i.domain ∩ W) ∩ i.flags ⁻¹' {d}).Finite ∧ _root_.IsDiscrete ((i.domain ∩ W) ∩ i.flags ⁻¹' {d}) := by
  have hf : ((i.domain ∩ W) ∩ i.flags ⁻¹' {d}).Finite := by
    apply (h.fibres (M.orbit d.fil)).1.subset
    rintro z ⟨⟨hz, hw⟩, hd⟩
    exact ⟨hw, (i.projects z hz).symm.trans (congrArg (fun B : Flag M ↦ M.orbit B.fil) hd)⟩
  exact ⟨hf, hf.isDiscrete⟩

/-- Translate the common dense open into the chartwise hypothesis of the
constant-rank argument, including at chart centres on the exceptional locus. -/
theorem GenericPeriod.chart_input (h : GenericPeriod M obs W) {n : ℕ}
    (c : Chart (ρ.An s) (Cn n)) :
    let t := c.target ∩ c.symm ⁻¹' W
    IsOpen t ∧ c.target ⊆ closure t ∧
      ∀ x ∈ t, ∀ᶠ y in 𝓝 x, (obs ∘ c.symm) y = (obs ∘ c.symm) x → y = x := by
  intro t
  have ot : IsOpen t := isOpen_iff_mem_nhds.mpr fun x hx ↦
    inter_mem (c.open_target.mem_nhds hx.1)
      ((c.symm_regAt hx.1).continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hx.2))
  refine ⟨ot, ?_, ?_⟩
  · intro x hx
    apply mem_closure_iff_nhds.mpr
    intro S hS
    have hS' : S ∈ 𝓝 (c (c.symm x)) := by rwa [c.right_inv hx]
    have hy := c.map_target hx
    obtain ⟨z, ⟨hz, hzs⟩, hzW⟩ := mem_closure_iff_nhds.mp (h.dense (c.symm x)) _
      (inter_mem (c.open_source.mem_nhds hy) ((c.regAt hy).continuousAt.preimage_mem_nhds hS'))
    exact ⟨c z, hzs, c.map_source hz, show c.symm (c z) ∈ W by rwa [c.left_inv hz]⟩
  · intro x hx
    obtain ⟨B, ho, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
      (h.fibres (obs (c.symm x))).2 (c.symm x) ⟨hx.2, rfl⟩
    have hb : c.symm x ∈ B := (show c.symm x ∈ B ∩ (W ∩ obs ⁻¹' {obs (c.symm x)}) by
      rw [he]; exact mem_singleton _).1
    filter_upwards [ot.mem_nhds hx,
      (c.symm_regAt hx.1).continuousAt.preimage_mem_nhds (ho.mem_nhds hb)] with y hy hyb
    intro eq
    have e : c.symm y = c.symm x := by
      change c.symm y ∈ ({c.symm x} : Set (ρ.An s))
      rw [← he]
      exact ⟨hyb, hy.2, eq⟩
    exact (c.right_inv hy.1).symm.trans ((congrArg c e).trans (c.right_inv hx.1))

open Q478.Hodge.HodgeGrading Positive.HodgeAdapter Positive.PeriodDifferential

/-- In every lift chart there is a neighbourhood with an open dense set of
full-rank points *over the isomorphism locus*. We retain the actual flag graph
coordinates and identify their kernel with the invisible tangent directions. -/
theorem GenericPeriod.full_rank_near [FiniteDimensional ℂ V] (h : GenericPeriod M obs W)
    {n : ℕ} {c : Chart (ρ.An s) (Cn n)} {a : Cn n} (ha : a ∈ c.target)
    {f : Cn n → Fil V} (hl : M.Lifts (obs ∘ c.symm) f a) :
    ∃ (F : Cn n → Flag M) (S G : Set (Cn n)),
      let g := fun y ↦ (F a).chart (F y)
      IsOpen S ∧ a ∈ S ∧ S ⊆ c.target ∧ IsOpen G ∧ G ⊆ S ∧ S ⊆ closure G ∧
      ∀ x ∈ G, c.symm x ∈ W ∧ f x = (F x).fil ∧ obs (c.symm x) = M.orbit (f x) ∧
        AnalyticAt ℂ g x ∧ diffRank g x = Module.finrank ℂ (Cn n) ∧ invisible f x = ⊥ := by
  obtain ⟨ot, dt, hi⟩ := h.chart_input c
  let H := fixing M f c.target
  let D := normedCommutant H
  let _ : NormedAddCommGroup ↥D := inferInstance
  let _ : NormedSpace ℂ ↥D := inferInstance
  let e : ↥D ≃ₗ[ℂ] commutant H := toCommutant H
  have ht := c.open_target.mem_nhds ha
  obtain ⟨F, Q, S, os, haS, hs, hp, oG, dG⟩ := lifts_full_rank_on (C := ↥D) e
    (Set.Subset.refl _) hl ht ot (mem_of_superset ht dt) (Eventually.of_forall hi)
  refine ⟨F, S, _, os, haS, hs, oG.inter ot, fun _ hx ↦ hx.1.1, ?_, ?_⟩
  · apply dG.trans
    apply closure_minimal _ isClosed_closure
    intro x hx
    exact mem_closure_iff_frequently.mpr
      (((mem_closure_iff_frequently.mp (dt (hs hx.1))).and_eventually
        (oG.eventually_mem hx)).mono fun _ hy ↦ ⟨hy.2, hy.1⟩)
  · rintro x ⟨⟨hx, hr⟩, hw⟩
    obtain ⟨he, _, heq, han, _, _, _, _, hk, _, _, hdiff, _⟩ := hp x hx
    have hrank := hdiff.trans hr
    refine ⟨hw.2, he, heq, han, hrank, ?_⟩
    rw [← hk, LinearMap.ker_eq_bot]
    exact full_rank_iff.mp hrank

/-- A single dense analytic open of the modification on which actual local
horizontal lifts exist with zero invisible tangent space. No choice of a chart
or of a branch is required as input. -/
theorem GenericPeriod.full_rank_open [FiniteDimensional ℂ V] (h : GenericPeriod M obs W) :
    ∃ D : Set (ρ.An s), IsOpen D ∧ Dense D ∧ D ⊆ W ∧
      ∀ y ∈ D, ∃ (n : ℕ) (c : Chart (ρ.An s) (Cn n)), y ∈ c.source ∧
        ∃ f : Cn n → Fil V, M.Lifts (obs ∘ c.symm) f (c y) ∧ invisible f (c y) = ⊥ := by
  let L := {y : ρ.An s | y ∈ W ∧ ∃ (n : ℕ) (c : Chart (ρ.An s) (Cn n)), y ∈ c.source ∧
    ∃ f : Cn n → Fil V, M.Lifts (obs ∘ c.symm) f (c y) ∧ invisible f (c y) = ⊥}
  refine ⟨interior L, isOpen_interior, ?_, fun _ hy ↦ (interior_subset hy).1,
    fun _ hy ↦ (interior_subset hy).2⟩
  intro y
  obtain ⟨n, c, hy, f, hl⟩ := h.lifts y
  obtain ⟨_, S, G, _, ha, hs, og, hg, hd, hr⟩ := h.full_rank_near (c.map_source hy) hl
  let B := G ∩ interior {x | M.Lifts (obs ∘ c.symm) f x}
  have ht : B ⊆ c.target := fun _ hx ↦ hs (hg hx.1)
  have ho := c.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (og.inter isOpen_interior) ht
  have hb : c.symm '' B ⊆ L := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hw, _, _, _, _, hk⟩ := hr x hx.1
    refine ⟨hw, n, c, c.map_target (ht hx), f, ?_⟩
    rw [c.right_inv (ht hx)]
    have hxL := interior_subset hx.2
    exact ⟨hxL, hk⟩
  have hn : {x | M.Lifts (obs ∘ c.symm) f x} ∈ 𝓝 (c y) := eventually_eventually_nhds.mpr hl
  have hc : c y ∈ closure B := mem_closure_iff_frequently.mpr
    ((mem_closure_iff_frequently.mp (hd ha)).and_eventually (interior_mem_nhds.mpr hn))
  have hm : c.symm (c y) ∈ closure (interior L) := by
    apply closure_mono (interior_maximal hb ho)
    apply mem_closure_iff_nhds.mpr
    intro T hT
    obtain ⟨z, hz, hzb⟩ := mem_closure_iff_nhds.mp hc _
      ((c.symm_regAt (c.map_source hy)).continuousAt.preimage_mem_nhds hT)
    exact ⟨c.symm z, hz, z, hzb, rfl⟩
  rwa [c.left_inv hy] at hm

/-- The dimension formulation of Theorem 6.1 suffices on a noetherian atlas.
Every singular closed point is itself an irreducible component of the singular
locus, and a noetherian space has only finitely many components. -/
theorem finite_singular_of_dim_le_zero (π : A ⟶ Sp K) [LocallyOfFinitePresentation π]
    [NoetherianSpace A] (hd : topologicalKrullDim ↥((π.smoothLocus : Set A)ᶜ) ≤ 0) :
    (closedPoints A \ (π.smoothLocus : Set A)).Finite := by
  let Z := (π.smoothLocus : Set A)ᶜ
  have hm : ∀ T : IrreducibleCloseds Z, IsMax T := Order.krullDim_nonpos_iff_forall_isMax.mp hd
  have hf : (closedPoints Z).Finite := by
    apply Set.Finite.of_finite_image (f := fun z : Z ↦ ({z} : Set Z)) _
      (fun _ _ _ _ he ↦ Set.singleton_injective he)
    apply NoetherianSpace.finite_irreducibleComponents.subset
    rw [irreducibleComponents_eq_maximals_closed]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨hz, isIrreducible_singleton⟩, ?_⟩
    intro T hT hsub
    exact hm ⟨{z}, isIrreducible_singleton, hz⟩ (b := ⟨T, hT.2, hT.1⟩) hsub
  apply (hf.image (fun z : Z ↦ z.val)).subset
  intro x hx
  exact ⟨⟨x, hx.2⟩, preimage_closedPoints_subset Subtype.val_injective continuous_subtype_val hx.1, rfl⟩

/-- From the dimension hypothesis in Theorem 6.1 to a nonempty dense open of
full-rank germs, contained in the open of finite fibres. The analytic space is
nonempty by density of geometric supports on the nonempty algebraic model. -/
theorem isolated_node_rank [CharZero K] [FiniteDimensional ℂ V] [NoetherianSpace A]
    (j : X ⟶ A) [IsClosedImmersion j] [IsIntegral X]
    {π : A ⟶ Sp K} [LocallyOfFinitePresentation π]
    {P : Resolution.Model (π.smoothLocus.ι ≫ π)} {p : P.Y ⟶ A}
    (hp : P.Resolves π.smoothLocus.ι π p) (hdim : 0 < topologicalKrullDim X)
    (hsing : topologicalKrullDim ↥((π.smoothLocus : Set A)ᶜ) ≤ 0)
    {period : π.An s → Set (Fil V)} (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (hl : LocalLifts M (period ∘ p.an hp.over)) :
    ∃ (U : X.Opens) (N : Resolution.Model (U.ι ≫ j ≫ π)) (q : N.Y ⟶ X)
      (hq : N.Resolves U.ι (j ≫ π) q),
      let o := period ∘ j.an (π' := π) rfl ∘ q.an hq.over
      let W := q.an hq.over ⁻¹' locus U.ι (j ≫ π) s
      DenseRange U.ι ∧ Surjective q ∧ GenericPeriod M o W ∧
      ∃ D : Set (N.π.An s), D.Nonempty ∧ IsOpen D ∧ Dense D ∧ D ⊆ W ∧
        ∀ y ∈ D, ∃ (n : ℕ) (c : Chart (N.π.An s) (Cn n)), y ∈ c.source ∧
          ∃ f : Cn n → Fil V, M.Lifts (o ∘ c.symm) f (c y) ∧ invisible f (c y) = ⊥ := by
  obtain ⟨U, N, q, _, hq, _, hd, hsur, _, h⟩ := isolated_node j hp hdim
    (finite_singular_of_dim_le_zero π hsing) hf hl
  obtain ⟨D, ho, hD, hw, hr⟩ := h.full_rank_open
  have : Nonempty N.Y := q.surjective.denseRange.nonempty
  have := IsQuasiProjective.locallyOfFiniteType N.π
  have : Nonempty (N.π.An s) := (N.π.denseRange_anSupport s).nonempty
  exact ⟨U, N, q, hq, hd, hsur, h, D, hD.nonempty, ho, hD, hw, hr⟩

end Positive.ResolutionFinite
