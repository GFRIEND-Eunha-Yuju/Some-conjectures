import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.NumberTheory.Transcendence.Geo.Point.Density
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
import OAI.NumberTheory.Transcendence.Geo.An.Affine
import Q478.ResolutionAtlas

/-!
# A common resolution for the transfer of lifts in §6

Work over a quasi-projective base in characteristic zero.  Resolve the reduced
closure of the common open in the relative fibre product, retaining the open
as the *entire* inverse image under both projections.  The maps are projective
even when the base is only quasi-projective.  No choice of resolution here is
asserted to commute with étale base change.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence

noncomputable section
namespace Q478.Res.Glue

variable {K : Type} [Field K] {U X Y Z : Scheme.{0}}

/-- Projectivity and the dense open imply surjectivity, including on components. -/
theorem surjective_of_resolves {u : U ⟶ Sp K} {M : Resolution.Model u}
    {i : U ⟶ X} {f : X ⟶ Sp K} {p : M.Y ⟶ X} (r : M.Resolves i f p)
    (hd : DenseRange i) : Surjective p := by
  have := r.projective
  have := IsProjective.isProper p
  have : IsDominant (M.j ≫ p) := by rw [r.comm]; exact ⟨hd⟩
  have := IsDominant.of_comp M.j p
  infer_instance

/-- Resolve a smooth dense open with the assembled characteristic-zero theorem. -/
theorem resolve_open [CharZero K] (i : U ⟶ X) [IsOpenImmersion i]
    (f : X ⟶ Sp K) [IsQuasiProjective f] (hs : Smooth (i ≫ f)) (hd : DenseRange i) :
    ∃ (M : Resolution.Model (i ≫ f)) (p : M.Y ⟶ X), M.Resolves i f p ∧ Surjective p := by
  let : Resolution := Resolution.assemblyStep
  obtain ⟨M, p, r⟩ := Resolution.resolve i f hs
  exact ⟨M, p, r, surjective_of_resolves r hd⟩

/-- For an immersion of a smooth scheme, the scheme-theoretic image is already
reduced.  The projective map to the ambient space factors through a surjective
resolution of precisely that closed subscheme. -/
theorem resolve_reduced_closure [CharZero K] (g : U ⟶ X) [IsImmersion g]
    (f : X ⟶ Sp K) [IsQuasiProjective f] {u : U ⟶ Sp K}
    (e : g ≫ f = u) (hs : Smooth u) :
    AlgebraicGeometry.IsReduced g.image ∧ Set.range g.imageι = closure (Set.range g) ∧
    ∃ (M : Resolution.Model u) (c : M.Y ⟶ g.image),
      M.Resolves g.toImage (g.imageι ≫ f) c ∧ Surjective c ∧ M.Resolves g f (c ≫ g.imageι) := by
  have := IsQuasiProjective.locallyOfFiniteType f
  have : QuasiCompact f := IsQuasiProjective.quasiCompact
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := {}
  have := g.isEmbedding.isInducing.noetherianSpace
  have := Smooth.isReduced u
  refine ⟨IsSchemeTheoreticallyDominant.isReduced g.toImage, ?_, ?_⟩
  · exact g.ker.range_subschemeι.trans g.support_ker
  have := IsProjective.of_isClosedImmersion g.imageι
  have := IsProjective.isQuasiProjective g.imageι
  have eg : g.toImage ≫ g.imageι ≫ f = u := by
    rw [← Category.assoc, g.toImage_imageι, e]
  clear e
  subst u
  obtain ⟨M, c, r, hc⟩ := resolve_open g.toImage (g.imageι ≫ f) hs g.toImage.denseRange
  have := r.projective
  refine ⟨M, c, r, hc, M.resolves_of (by rw [Category.assoc, r.over])
    (by rw [← Category.assoc, r.comm, g.toImage_imageι]) ?_⟩
  rw [← r.preimage]
  rintro y ⟨x, hx⟩
  refine ⟨x, g.imageι.isClosedEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, g.toImage_imageι]
  exact hx

/-- Preserving the full open under composition is what makes each comparison
map an isomorphism above the prescribed open. -/
private theorem project_resolution {u : U ⟶ Sp K} {M : Resolution.Model u}
    {j : U ⟶ Y} {l : Y ⟶ Sp K} {t : M.Y ⟶ Y} (r : M.Resolves j l t)
    {i : U ⟶ X} [Mono i] {f : X ⟶ Sp K} {p : Y ⟶ X} [IsProjective p]
    (sq : IsPullback j (𝟙 U) p i) (e : p ≫ f = l) : M.Resolves i f (t ≫ p) := by
  have := r.projective
  have pre : Set.range j = p ⁻¹' Set.range i := by
    simpa using Scheme.image_preimage_eq_of_isPullback sq.flip Set.univ
  refine M.resolves_of (by rw [Category.assoc, e, r.over])
    (by rw [← Category.assoc, r.comm, sq.w, Category.id_comp]) ?_
  rw [← r.preimage, pre]
  exact Set.Subset.rfl

/-- The comparison maps are projective surjections over the base.  Each
`Resolves` also carries the actual Cartesian square with the specified open. -/
structure Common (i : U ⟶ X) (f : X ⟶ Sp K) (p : Y ⟶ X) (q : Z ⟶ X)
    (j : U ⟶ Y) (l : U ⟶ Z) (M : Resolution.Model (i ≫ f)) (a : M.Y ⟶ Y) (b : M.Y ⟶ Z) : Prop where
  comm : a ≫ p = b ≫ q
  left : M.Resolves j (p ≫ f) a
  right : M.Resolves l (q ≫ f) b
  base : M.Resolves i f (a ≫ p)
  onto_left : Surjective a
  onto_right : Surjective b
  onto_base : Surjective (a ≫ p)

/-- The relative graph construction. The sources of `p` and `q` may even be
singular outside the common open.  No resolution or comparison map is an input. -/
theorem common_resolution [CharZero K] (i : U ⟶ X) [IsOpenImmersion i]
    (f : X ⟶ Sp K) [IsQuasiProjective f] (hs : Smooth (i ≫ f)) (hi : DenseRange i)
    (p : Y ⟶ X) (q : Z ⟶ X) [IsProjective p] [IsProjective q]
    (j : U ⟶ Y) (l : U ⟶ Z) (sj : IsPullback j (𝟙 U) p i)
    (sl : IsPullback l (𝟙 U) q i) (hj : DenseRange j) (hl : DenseRange l) :
    ∃ (M : Resolution.Model (i ≫ f)) (a : M.Y ⟶ Y) (b : M.Y ⟶ Z),
      Common i f p q j l M a b := by
  have : IsOpenImmersion j := MorphismProperty.of_isPullback sj.flip inferInstance
  have : IsOpenImmersion l := MorphismProperty.of_isPullback sl.flip inferInstance
  let g := pullback.lift j l (sj.w.trans sl.w.symm)
  have gj : IsPullback g (𝟙 U) (pullback.fst p q) j := by
    refine IsPullback.of_right ?_ (by rw [Category.id_comp]; exact pullback.lift_fst ..)
      (IsPullback.of_hasPullback p q).flip
    rw [show g ≫ pullback.snd p q = l from pullback.lift_snd .., sj.w, Category.id_comp]
    exact sl
  have gl : IsPullback g (𝟙 U) (pullback.snd p q) l := by
    refine IsPullback.of_right ?_ (by rw [Category.id_comp]; exact pullback.lift_snd ..)
      (IsPullback.of_hasPullback p q)
    rw [show g ≫ pullback.fst p q = j from pullback.lift_fst .., sl.w, Category.id_comp]
    exact sj
  have : IsOpenImmersion g := MorphismProperty.of_isPullback gj.flip inferInstance
  have := IsProjective.isQuasiProjective p
  have := IsProjective.isQuasiProjective (pullback.fst p q)
  let v := pullback.fst p q ≫ p ≫ f
  have eg : g ≫ v = i ≫ f := by
    unfold v
    rw [← Category.assoc, gj.w, Category.id_comp, ← Category.assoc, sj.w, Category.id_comp]
  obtain ⟨_, _, M, c, _, _, r⟩ := resolve_reduced_closure g v eg hs
  have left := project_resolution r gj (f := p ≫ f) rfl
  have right := project_resolution r gl (f := q ≫ f)
    (by unfold v; rw [← Category.assoc, ← pullback.condition, Category.assoc])
  have base := project_resolution left sj (f := f) rfl
  exact ⟨M, _, _, by simp only [Category.assoc, pullback.condition], left, right,
    base, surjective_of_resolves left hj, surjective_of_resolves right hl,
    surjective_of_resolves base hi⟩

/-- In particular, two resolution models over the same open admit a third.
No smoothness, density or projectivity proofs for the two models are needed. -/
theorem common_models [CharZero K] {i : U ⟶ X} [IsOpenImmersion i]
    {f : X ⟶ Sp K} [IsQuasiProjective f] (hi : DenseRange i)
    {L R : Resolution.Model (i ≫ f)} {p : L.Y ⟶ X} {q : R.Y ⟶ X}
    (hp : L.Resolves i f p) (hq : R.Resolves i f q) :
    ∃ (M : Resolution.Model (i ≫ f)) (a : M.Y ⟶ L.Y) (b : M.Y ⟶ R.Y),
      Common i f p q L.j R.j M a b := by
  have := hp.projective
  have := hq.projective
  have hs : Smooth (i ≫ f) := by rw [← L.over]; infer_instance
  exact common_resolution i f hs hi p q L.j R.j hp.isPullback hq.isPullback L.dense R.dense

/-- The inverse of a restriction is the canonical copy of the common open. -/
def sectionOver (p : Y ⟶ X) (V : X.Opens) [IsIso (p ∣_ V)] : V.toScheme ⟶ Y :=
  inv (p ∣_ V) ≫ (p ⁻¹ᵁ V).ι

theorem sectionOver_cartesian (p : Y ⟶ X) (V : X.Opens) [IsIso (p ∣_ V)] :
    IsPullback (sectionOver p V) (𝟙 _) p V.ι := by
  exact (isPullback_morphismRestrict p V).flip.of_iso (asIso (p ∣_ V))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [sectionOver]) (by simp) (by simp) (by simp)

private theorem sectionOver_dense (p : Y ⟶ X) (V : X.Opens) [IsIso (p ∣_ V)]
    (h : Dense (p ⁻¹' (V : Set X))) : DenseRange (sectionOver p V) := by
  have e : Set.range (sectionOver p V) = p ⁻¹' Set.range V.ι := by
    simpa using Scheme.image_preimage_eq_of_isPullback (sectionOver_cartesian p V).flip Set.univ
  unfold DenseRange
  rwa [e, V.range_ι]

/-- Input in terms of the two restrictions to an actual open of the base.
Density upstairs excludes extra components supported over its complement. -/
theorem common_of_restrictions [CharZero K] (f : X ⟶ Sp K) [IsQuasiProjective f]
    (V : X.Opens) (hs : Smooth (V.ι ≫ f)) (hd : Dense (V : Set X))
    (p : Y ⟶ X) (q : Z ⟶ X) [IsProjective p] [IsProjective q]
    [IsIso (p ∣_ V)] [IsIso (q ∣_ V)]
    (hp : Dense (p ⁻¹' (V : Set X))) (hq : Dense (q ⁻¹' (V : Set X))) :
    ∃ (M : Resolution.Model (V.ι ≫ f)) (a : M.Y ⟶ Y) (b : M.Y ⟶ Z),
      Common V.ι f p q (sectionOver p V) (sectionOver q V) M a b := by
  have hi : DenseRange V.ι := by unfold DenseRange; rwa [V.range_ι]
  exact common_resolution V.ι f hs hi p q _ _ (sectionOver_cartesian p V)
    (sectionOver_cartesian q V) (sectionOver_dense p V hp) (sectionOver_dense q V hq)

/-- Proper maps from quasi-projective varieties to a quasi-projective base
are sufficient.  This variant does not require relative embeddings as inputs. -/
theorem common_of_proper [CharZero K] (f : X ⟶ Sp K) [IsQuasiProjective f]
    (V : X.Opens) (hs : Smooth (V.ι ≫ f)) (hd : Dense (V : Set X))
    (p : Y ⟶ X) (q : Z ⟶ X) [IsProper p] [IsProper q]
    [IsQuasiProjective (p ≫ f)] [IsQuasiProjective (q ≫ f)]
    [IsIso (p ∣_ V)] [IsIso (q ∣_ V)]
    (hp : Dense (p ⁻¹' (V : Set X))) (hq : Dense (q ⁻¹' (V : Set X))) :
    ∃ (M : Resolution.Model (V.ι ≫ f)) (a : M.Y ⟶ Y) (b : M.Y ⟶ Z),
      Common V.ι f p q (sectionOver p V) (sectionOver q V) M a b := by
  have : IsProjective p := (isProjective_iff p).mpr
    ⟨(IsQuasiProjective.comp_iff p f).mp inferInstance, inferInstance⟩
  have : IsProjective q := (isProjective_iff q).mpr
    ⟨(IsQuasiProjective.comp_iff q f).mp inferInstance, inferInstance⟩
  exact common_of_restrictions f V hs hd p q hp hq

/-! ## The comparison on complex points -/

open Set Filter Topology
open scoped Manifold ContDiff
open OAI.NumberTheory.Transcendence.Analytic

/-- The complex points of the specified open, for a fixed embedding of the field. -/
def locus (i : U ⟶ X) (f : X ⟶ Sp K) (s : (Sp K).pt ℂ) : Set (f.An s) :=
  (f.anSupport s) ⁻¹' Set.range i

section Analytification

variable {u : U ⟶ Sp K} {M : Resolution.Model u} {i : U ⟶ X} [IsOpenImmersion i]
    {f : X ⟶ Sp K} {p : M.Y ⟶ X} (r : M.Resolves i f p) (s : (Sp K).pt ℂ)

include r

omit [IsOpenImmersion i] in
private theorem over_open : i ≫ f = u := by
  rw [← r.comm, Category.assoc, r.over, M.over]

omit [IsOpenImmersion i] in
private theorem an_open_comp :
    p.an (s := s) r.over ∘ M.j.an M.over = i.an (over_open r) := by
  funext x
  apply Subtype.ext
  change p.pt (M.j.pt x.val) = i.pt x.val
  rw [← Scheme.pt.pt_comp, r.comm]

/-- The actual analytic isomorphism locus is dense upstairs as well. -/
theorem analytic_resolution [LocallyOfFiniteType f] (hi : DenseRange i) :
    IsOpen (locus i f s) ∧ Dense (locus i f s) ∧ IsProperMap (p.an (s := s) r.over) ∧
    Function.Surjective (p.an (s := s) r.over) ∧
    InjOn (p.an r.over) (p.an r.over ⁻¹' locus i f s) ∧ Dense (p.an r.over ⁻¹' locus i f s) := by
  have := r.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.locallyOfFiniteType M.π
  have pre : p.an r.over ⁻¹' locus i f s = Set.range (M.j.an (s := s) M.over) := by
    rw [M.j.range_an_support]
    ext x
    change x.val.support ∈ p ⁻¹' Set.range i ↔ x.val.support ∈ Set.range M.j
    rw [r.preimage]
  refine ⟨i.isOpenEmbedding.isOpen_range.preimage (f.anSupport s).continuous,
    f.dense_anSupport_open s i.isOpenEmbedding.isOpen_range hi, p.isProperMap_an r.over,
    ?_, ?_, ?_⟩
  · have := surjective_of_resolves r hi
    exact fun x => (p.mem_range_an r.over x).mpr (p.surjective _)
  · rw [pre]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    apply congrArg (M.j.an M.over)
    apply (i.isOpenEmbedding_an (s := s) (over_open r)).injective
    rw [← an_open_comp r s]
    exact h
  · rw [pre, M.j.range_an_support]
    exact M.π.dense_anSupport_open s M.j.isOpenEmbedding.isOpen_range M.dense

/-- The inverse is constructed from the two algebraic open immersions.
No section on the exceptional locus is used. -/
theorem inverse_on_open (x : f.An s) (hx : x ∈ locus i f s) :
    ∃ d : f.An s → M.π.An s, HolAt d x ∧ p.an r.over ∘ d =ᶠ[𝓝 x] id := by
  have hr : x ∈ Set.range (i.an (over_open r)) := by rw [i.range_an_support]; exact hx
  have : Nonempty (u.An s) := ⟨hr.choose⟩
  let C := i.anOpenChart (s := s) (over_open r)
  have ht : x ∈ C.target := by unfold C; rw [i.anOpenChart_target]; exact hr
  refine ⟨M.j.an M.over ∘ C.symm, (M.j.regAt_an M.over _).comp (C.symm_regAt ht), ?_⟩
  rw [← Function.comp_assoc, an_open_comp r s]
  exact C.eventually_right_inv ht

end Analytification

/-! ## Passage from holomorphic plots to the charts used by §6 -/

section Charts

variable {T T' : Type} [TopologicalSpace T] [Plots T] [TopologicalSpace T'] [Plots T']
    {n m : ℕ}

/-- Compatibility of the chosen mathlib charts with the analytification. -/
structure Compatible (T : Type) [TopologicalSpace T] [Plots T] (n : ℕ)
    [ChartedSpace (Cn n) T] : Prop where
  forward : ∀ x : T, HolAt (chartAt (Cn n) x) x
  backward : ∀ x : T, HolAt (chartAt (Cn n) x).symm (chartAt (Cn n) x x)

theorem compatible_space (hd : PureDim T n) :
    ∃ _c : ChartedSpace (Cn n) T, Compatible T n ∧ IsManifold 𝓘(ℂ, Cn n) ω T := by
  choose c hc using hd
  let : ChartedSpace (Cn n) T :=
    ⟨Set.range (fun x => (c x).toOpenPartialHomeomorph),
      (fun x => (c x).toOpenPartialHomeomorph), hc, fun x => Set.mem_range_self x⟩
  refine ⟨this, ⟨fun x => (c x).regAt (hc x),
    fun x => (c x).symm_regAt ((c x).map_source (hc x))⟩, ?_⟩
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ z hz
  have h : z ∈ (c x).target ∧ (c x).symm z ∈ (c y).source := hz.1
  exact (((c y).regAt h.2).comp ((c x).symm_regAt h.1)).analyticAt.contDiffAt.contDiffWithinAt

/-- Pure dimension can be checked on the common open, before constructing `M`. -/
theorem model_charts {u : U ⟶ Sp K} (M : Resolution.Model u) (s : (Sp K).pt ℂ)
    (hd : ∀ x, u.rdim x = n) :
    ∃ _c : ChartedSpace (Cn n) (M.π.An s), Compatible (M.π.An s) n ∧
      IsManifold 𝓘(ℂ, Cn n) ω (M.π.An s) := by
  have hdim (y : M.Y) : M.π.rdim y = n := by
    refine M.dense.induction_on y
      (isClosed_eq M.π.isLocallyConstant_rdim.continuous continuous_const) (fun x => ?_)
    have hx : (M.j ≫ M.π).rdim x = n := by rw [M.over, hd]
    rwa [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add] at hx
  apply compatible_space
  intro x
  rw [← hdim x.val.support]
  exact (M.π.smoothAt _).hasDim_an

theorem compatible_cn (n : ℕ) : Compatible (Cn n) n :=
  ⟨fun _ => regAt_id, fun _ => regAt_id⟩

theorem Compatible.contMDiffAt [ChartedSpace (Cn n) T] [ChartedSpace (Cn m) T']
    (a : Compatible T n) (b : Compatible T' m) {g : T → T'} {x : T} (h : HolAt g x) :
    ContMDiffAt 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn m) ω g x := by
  apply contMDiffAt_iff.mpr
  refine ⟨h.continuousAt, ?_⟩
  have h' : HolAt (chartAt (Cn m) (g x) ∘ g) ((chartAt (Cn n) x).symm (chartAt (Cn n) x x)) := by
    rw [(chartAt (Cn n) x).left_inv (mem_chart_source _ _)]
    exact (b.forward _).comp h
  exact (h'.comp (a.backward x)).analyticAt.contDiffAt.contDiffWithinAt

end Charts

section Ambient

variable {n m : ℕ} {i : U ⟶ X} {f : X ⟶ Sp K} {s : (Sp K).pt ℂ}

/-- The embedding may have singular image outside the chosen open. -/
structure Ambient (e : f.An s → Cn m) (R : Set (f.An s)) : Prop where
  embed : IsEmbedding e
  hol : ∀ x, HolAt e x
  immersive : ∀ x ∈ R, HolImmersionAt e x

/-- The ambient data come from an algebraic immersion on an affine patch. -/
theorem affine_ambient [IsOpenImmersion i] (hs : Smooth (i ≫ f))
    (t : X ⟶ 𝔸(Fin m; Sp K)) [IsImmersion t] (ht : t ≫ (𝔸(Fin m; Sp K) ↘ Sp K) = f) :
    Ambient (AffineSpace.anHomeomorph (Fin m) s ∘ t.an ht) (locus i f s) := by
  let e := AffineSpace.anHomeomorph (Fin m) s
  refine ⟨e.isEmbedding.comp (t.isEmbedding_an ht), fun x =>
    (AffineSpace.regAt_anHomeomorph _).comp (t.regAt_an ht x), ?_⟩
  intro x hx
  have sm : f.SmoothAt x.val.support := by
    obtain ⟨y, hy⟩ : x.val.support ∈ Set.range i := hx
    rw [← hy]
    exact ((i ≫ f).smoothAt y).of_open
  have h : HolImmersionAt e (t.an ht x) :=
    ⟨AffineSpace.regAt_anHomeomorph _, e.symm, AffineSpace.regAt_anHomeomorph_symm s _,
      Filter.Eventually.of_forall (fun _ => e.symm_apply_apply _)⟩
  exact h.comp (t.holImmersionAt_an ht sm
    (Scheme.Hom.formallyUnramified_iff_forall_mapOs.mp inferInstance _))

/-- Local extension of the inverse to the ambient vector space. -/
theorem regular_inverse {u : U ⟶ Sp K} {M : Resolution.Model u} {p : M.Y ⟶ X}
    [IsOpenImmersion i] (r : M.Resolves i f p) [ChartedSpace (Cn n) (M.π.An s)]
    (hc : Compatible (M.π.An s) n) {e : f.An s → Cn m} (he : Ambient e (locus i f s)) :
    RegularInverse (Cn n) e (p.an r.over) (locus i f s) := by
  intro x hx
  obtain ⟨d, hd, ed⟩ := inverse_on_open r s x hx
  obtain ⟨g, hg, eg⟩ := (he.immersive x hx).exists_retract
  have eq : g (e x) = x := eg.self_of_nhds
  refine ⟨d ∘ g, (compatible_cn m).contMDiffAt hc (RegAt.comp ?_ hg), ?_⟩
  · rw [eq]
    exact hd
  · exact (eg.fun_comp (p.an r.over ∘ d)).trans ed

end Ambient

/-! ## Horizontal branches on the common resolution -/

section Transfer

variable {D F I P : Type*} [TopologicalSpace D] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [ChartedSpace F D] {n m k : ℕ} {s : (Sp K).pt ℂ} {i : U ⟶ X} {f : X ⟶ Sp K}
    {p : Y ⟶ X} {q : Z ⟶ X} {j : U ⟶ Y} {l : U ⟶ Z}
    {period : f.An s → P} {proj : D → P} {H : Set (TangentBundle 𝓘(ℂ, F) D)}

/-- Only the given local lifts on a smooth space. No descent, finiteness,
continuation or conditions on an exceptional fibre are part of this input. -/
structure Lifts {T : Type} [TopologicalSpace T] (n : ℕ) [ChartedSpace (Cn n) T]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F D]
    (period : T → P) (proj : D → P) (H : Set (TangentBundle 𝓘(ℂ, F) D))
    (W : I → Set T) (g : I → T → D) : Prop where
  opens : ∀ t, IsOpen (W t)
  covers : ∀ x, ∃ t, x ∈ W t
  branches : ∀ t, ContMDiffOn 𝓘(ℂ, Cn n) 𝓘(ℂ, F) ω (g t) (W t)
  projects : ∀ t x, x ∈ W t → proj (g t x) = period x
  horizontal : ∀ t (v : TangentBundle 𝓘(ℂ, Cn n) T), v.proj ∈ W t →
    tangentMap 𝓘(ℂ, Cn n) 𝓘(ℂ, F) (g t) v ∈ H

/-- Produce exactly the input to `ResolutionPatch.chart_at` from an algebraic
resolution, the scalar extension property and branches on its source. -/
theorem patch_of_resolves {u : U ⟶ Sp K} {M : Resolution.Model u} {r : M.Y ⟶ X}
    [IsOpenImmersion i] [LocallyOfFiniteType f] (hr : M.Resolves i f r) (hi : DenseRange i)
    [ChartedSpace (Cn n) (M.π.An s)] (hc : Compatible (M.π.An s) n)
    {e : f.An s → Cn m} (he : Ambient e (locus i f s)) (hn : ScalarRemovable e (locus i f s))
    {W : I → Set (M.π.An s)} {g : I → M.π.An s → D}
    (h : Lifts n F (period ∘ r.an hr.over) proj H W g) :
    ResolutionPatch (Cn n) F e (locus i f s) (r.an hr.over) period proj H W g := by
  obtain ⟨ho, hd, hp, _, hj, hd'⟩ := analytic_resolution hr s hi
  exact ⟨he.embed, ho, hd, hn, regular_inverse hr hc he, hp,
    fun x => hc.contMDiffAt (compatible_cn m) ((he.hol _).comp (r.regAt_an hr.over x)),
    hj, hd', h.opens, h.covers, h.branches, h.projects, h.horizontal⟩

variable {M : Resolution.Model (i ≫ f)} {a : M.Y ⟶ Y} {b : M.Y ⟶ Z}
    {W : I → Set ((p ≫ f).An s)} {g : I → (p ≫ f).An s → D}

/-- Commutativity on complex points, with no choice of inverses. -/
theorem Common.square (c : Common i f p q j l M a b) (x : M.π.An s) :
    p.an (π' := f) rfl (a.an c.left.over x) = q.an (π' := f) rfl (b.an c.right.over x) := by
  apply Subtype.ext
  change p.pt (a.pt x.val) = q.pt (b.pt x.val)
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, c.comm]

/-- Pull every original branch back along the left projection, with projection
identity for the right one. Horizontality follows from the tangent chain rule. -/
theorem Common.pull (c : Common i f p q j l M a b)
    [ChartedSpace (Cn n) (M.π.An s)] (hc : Compatible (M.π.An s) n)
    [ChartedSpace (Cn k) ((p ≫ f).An s)] (hy : Compatible ((p ≫ f).An s) k)
    (h : Lifts k F (period ∘ p.an (π' := f) rfl) proj H W g) :
    Lifts n F (period ∘ q.an (π' := f) rfl ∘ b.an c.right.over) proj H
      (fun t => a.an c.left.over ⁻¹' W t) (fun t => g t ∘ a.an c.left.over) := by
  have ha : ContMDiff 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn k) ω (a.an (s := s) c.left.over) :=
    fun x => hc.contMDiffAt hy (a.regAt_an c.left.over x)
  refine ⟨fun t => (h.opens t).preimage ha.continuous, fun x => h.covers (a.an c.left.over x),
    fun t => (h.branches t).comp ha.contMDiffOn (fun _ hx => hx), ?_, ?_⟩
  · intro t x hx
    exact (h.projects t _ hx).trans (congrArg period (c.square x))
  · intro t v hv
    have df := ((h.branches t).contMDiffAt ((h.opens t).mem_nhds
      (show a.an c.left.over v.proj ∈ W t from hv))).mdifferentiableAt (by simp)
    rw [tangentMap_comp_at v df ((ha _).mdifferentiableAt (by simp))]
    exact h.horizontal t _ hv

/-- Build the common resolution and its analytic atlas simultaneously. The only
branches supplied are on `Y`. In particular the right-hand model `Z` can be
fixed independently, before any choices of branches or of their pullbacks. -/
theorem common_transfer [CharZero K] [IsOpenImmersion i] [IsQuasiProjective f]
    (hs : Smooth (i ≫ f)) (hi : DenseRange i) (hd : ∀ x, (i ≫ f).rdim x = n)
    [IsProjective p] [IsProjective q] (sj : IsPullback j (𝟙 U) p i)
    (sl : IsPullback l (𝟙 U) q i) (hj : DenseRange j) (hl : DenseRange l)
    [ChartedSpace (Cn k) ((p ≫ f).An s)] (hy : Compatible ((p ≫ f).An s) k)
    (h : Lifts k F (period ∘ p.an (π' := f) rfl) proj H W g) :
    ∃ (N : Resolution.Model (i ≫ f)) (a : N.Y ⟶ Y) (b : N.Y ⟶ Z)
      (c : Common i f p q j l N a b) (_d : ChartedSpace (Cn n) (N.π.An s)),
      Compatible (N.π.An s) n ∧ IsManifold 𝓘(ℂ, Cn n) ω (N.π.An s) ∧
      Lifts n F (period ∘ q.an (π' := f) rfl ∘ b.an c.right.over) proj H
        (fun t => a.an c.left.over ⁻¹' W t) (fun t => g t ∘ a.an c.left.over) := by
  obtain ⟨N, a, b, c⟩ := common_resolution i f hs hi p q j l sj sl hj hl
  obtain ⟨d, hc, hm⟩ := model_charts N s hd
  exact ⟨N, a, b, c, d, hc, hm, c.pull hc hy h⟩

theorem Common.factor (c : Common i f p q j l M a b) (s : (Sp K).pt ℂ) :
    (a ≫ p).an (s := s) c.base.over = q.an (π' := f) rfl ∘ b.an c.right.over := by
  rw [a.an_comp c.left.over p (π'' := f) rfl]
  exact funext c.square

/-- Finiteness on the *original* atlas controls the pulled branches on the
common isomorphism open, without claiming finiteness on contracted fibres. -/
theorem Common.finite_on_open [IsOpenImmersion i] [LocallyOfFiniteType f]
    (c : Common i f p q j l M a b) (hi : DenseRange i)
    [ChartedSpace (Cn n) (M.π.An s)] {V : I → Set (M.π.An s)} {v : I → M.π.An s → D}
    (h : Lifts n F (period ∘ q.an (π' := f) rfl ∘ b.an c.right.over) proj H V v)
    (hfin : ∀ d, (period ⁻¹' {d}).Finite) (t : I) (d : D) :
    ((V t ∩ (a ≫ p).an c.base.over ⁻¹' locus i f s) ∩ v t ⁻¹' {d}).Finite := by
  have inj := (analytic_resolution c.base s hi).2.2.2.2.1
  rw [← c.factor s] at h
  exact finite_lift_fibres_on _ _ period proj (v t) (inj.mono inter_subset_right)
    hfin (fun x hx => h.projects t x hx.1) d

/-- From one given resolution carrying branches, choose a second model using
only the base and the smooth open. The comparison then gives a patch over the
original base for the §6 criterion. The maps, charted space, and branches on
the common refinement are all outputs. No functoriality is asserted. -/
theorem resolved_patch [CharZero K] [IsOpenImmersion i] [IsQuasiProjective f]
    (hs : Smooth (i ≫ f)) (hi : DenseRange i) (hd : ∀ x, (i ≫ f).rdim x = n)
    [IsProjective p] (sj : IsPullback j (𝟙 U) p i) (hj : DenseRange j)
    [ChartedSpace (Cn k) ((p ≫ f).An s)] (hy : Compatible ((p ≫ f).An s) k)
    (h : Lifts k F (period ∘ p.an (π' := f) rfl) proj H W g)
    {e : f.An s → Cn m} (he : Ambient e (locus i f s)) (hn : ScalarRemovable e (locus i f s)) :
    ∃ (R : Resolution.Model (i ≫ f)) (q : R.Y ⟶ X), R.Resolves i f q ∧
    ∃ (N : Resolution.Model (i ≫ f)) (a : N.Y ⟶ Y) (b : N.Y ⟶ R.Y)
      (c : Common i f p q j R.j N a b) (_d : ChartedSpace (Cn n) (N.π.An s)),
      Compatible (N.π.An s) n ∧ IsManifold 𝓘(ℂ, Cn n) ω (N.π.An s) ∧
      ResolutionPatch (Cn n) F e (locus i f s) ((a ≫ p).an c.base.over) period proj H
        (fun t => a.an c.left.over ⁻¹' W t) (fun t => g t ∘ a.an c.left.over) := by
  obtain ⟨R, q, hq, _⟩ := resolve_open i f hs hi
  have := hq.projective
  have := IsQuasiProjective.locallyOfFiniteType f
  obtain ⟨N, a, b, c, d, hc, hm, hv⟩ := common_transfer hs hi hd sj hq.isPullback hj R.dense hy h
  rw [← c.factor s] at hv
  exact ⟨R, q, hq, N, a, b, c, d, hc, hm, patch_of_resolves c.base hi hc he hn hv⟩

end Transfer

end Q478.Res.Glue
