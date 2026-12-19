import TheoremSixFibre

/-!
# §6. Isolated singularities on finite comparison parts

A positive saturated-connected part can be reducible. Its comparison with the
original atlas is finite and need not be an immersion. We use the open where
both the part and its image on the reduced original atlas are smooth.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Topology TopologicalSpace Filter Set
open scoped Manifold ContDiff
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.Active Positive.PathGeneration
open Positive.ResolutionFinite Positive.ResolutionArrows Positive.ResolutionAnalytic
open Positive.OrderComparison Positive.Resolved
namespace Positive.TheoremSix.Isolated
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section Density
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}

/-- An étale endpoint preserves and reflects isolated points. -/
theorem open_point_iff {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] (x : X) :
    IsOpen ({f x} : Set Y) ↔ IsOpen ({x} : Set X) := by
  have : LocallyQuasiFinite f := Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified f
  constructor
  · intro h
    obtain ⟨U,ho,eq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
      (f.isDiscrete_preimage_singleton (f x)) x rfl
    rw [← eq]
    exact ho.inter (h.preimage f.continuous)
  · intro h
    rw [← image_singleton]
    exact f.isOpenMap _ h

/-- The isolated points form a finite saturated clopen. In particular the
positive part has no isolated components even when it is disconnected. -/
theorem no_open_point (hc : SaturatedConnected I) (hd : 0 < topologicalKrullDim B.U)
    (x : B.U) : ¬ IsOpen ({x} : Set B.U) := by
  have : IsSFT I.obj.π := I.objFT
  have : JacobsonSpace B.U := LocallyOfFiniteType.jacobsonSpace I.obj.π
  have : IsLocallyNoetherian B.U := LocallyOfFiniteType.isLocallyNoetherian I.obj.π
  have : CompactSpace B.U := QuasiCompact.compactSpace_of_compactSpace I.obj.π
  have : AlgebraicGeometry.IsNoetherian B.U := {}
  let T := {y : B.U | IsOpen ({y} : Set B.U)}
  have ds : _root_.IsDiscrete T := isDiscrete_iff_forall_mem_exists_isOpen.mpr
    fun y hy ↦ ⟨{y},hy,inter_eq_self_of_subset_left (singleton_subset_iff.mpr hy)⟩
  have : DiscreteTopology T := isDiscrete_iff_discreteTopology.mp ds
  have : Finite T := finite_of_compact_of_discrete
  have cl : IsClopen T := by
    rw [← T.biUnion_of_singleton]
    exact ⟨T.toFinite.isClosed_biUnion fun _ h ↦
      isClosed_singleton_of_isLocallyClosed_singleton (IsOpen.isLocallyClosed h),
      isOpen_biUnion fun _ h ↦ h⟩
  intro hx
  have eq := hc.2 T cl (fun r ↦ (open_point_iff B.s r).trans (open_point_iff B.t r).symm) ⟨x,hx⟩
  have : DiscreteTopology B.U := isDiscrete_univ_iff.mp (eq ▸ ds)
  exact hd.not_ge (topologicalKrullDim_zero_of_discreteTopology B.U)

/-- This uses the dimension condition on the original atlas, with no
irreducibility or dominance assumption on the comparison map. -/
theorem dense_preimage (hc : SaturatedConnected I) (hd : 0 < topologicalKrullDim B.U)
    (g : I.obj ⟶ J.reduced.obj) [IsFinite g.hom]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0) :
    Dense (g.hom ⁻¹' (J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)) := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : IsSFT I.obj.π := I.objFT
  have := LocallyOfFiniteType.jacobsonSpace J.reduced.obj.π
  have := LocallyOfFiniteType.jacobsonSpace I.obj.π
  have := LocallyOfFiniteType.isLocallyNoetherian J.reduced.obj.π
  have := QuasiCompact.compactSpace_of_compactSpace J.reduced.obj.π
  have : AlgebraicGeometry.IsNoetherian J.reduced.obj.X := {}
  have fin := g.hom.finite_preimage (finite_singular_of_dim_le_zero J.reduced.obj.π dim)
  apply dense_iff_inter_open.mpr
  intro O ho hne
  by_contra hn
  have : JacobsonSpace O := JacobsonSpace.of_isOpenEmbedding ho.isOpenEmbedding_subtypeVal
  have fd : (closedPoints O).Finite := by
    rw [← ho.isOpenEmbedding_subtypeVal.preimage_closedPoints]
    apply (fin.preimage Subtype.val_injective.injOn).subset
    intro x hx
    exact ⟨g.hom.closePoints_subset_preimage_closedPoints hx,fun h ↦ hn ⟨x.val,x.property,h⟩⟩
  have := JacobsonSpace.discreteTopology fd
  obtain ⟨x,hx⟩ := hne
  apply no_open_point hc hd x
  simpa only [image_singleton] using ho.isOpenMap_subtype_val _ (isOpen_discrete ({⟨x,hx⟩} : Set O))

/-- A finite morphism from the reduced part factors through the reduced atlas.
Its point map followed by the canonical homeomorphism is the original map. -/
theorem factor_finite [AlgebraicGeometry.IsReduced I.obj.X]
    (f : I.obj ⟶ J.obj) [IsFinite f.hom] :
    ∃ g : I.obj ⟶ J.reduced.obj, IsFinite g.hom ∧ g ≫ J.reductionObj = f ∧
      ∀ x, J.objPoints (g.pt x) = f.pt x := by
  obtain ⟨a,ha⟩ := AtlasReduction.exists_lift f.hom
  have : IsFinite (a ≫ AtlasReduction.ι R.U) := ha.symm ▸ ‹IsFinite f.hom›
  have h : IsFinite a := IsFinite.of_comp a (AtlasReduction.ι R.U)
  let g : I.obj ⟶ J.reduced.obj := ⟨a,by
    change a ≫ AtlasReduction.ι R.U ≫ J.obj.π = I.obj.π
    rw [← Category.assoc, ha, f.over]⟩
  have eq : g ≫ J.reductionObj = f := SFT.Hom.ext ha
  exact ⟨g,h,eq,fun x ↦ congrArg (fun k : I.obj ⟶ J.obj ↦ k.pt x) eq⟩

scoped instance partLfp (I : ComplexAtlas B) : LocallyOfFinitePresentation I.obj.π := by
  have : IsSFT I.obj.π := I.objFT
  exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

/-- Intersect with the smooth locus of the part itself. No density input
or condition on the number of components of the part is needed. -/
theorem comparison_open [AlgebraicGeometry.IsReduced I.obj.X]
    (hc : SaturatedConnected I) (hd : 0 < topologicalKrullDim B.U)
    (g : I.obj ⟶ J.reduced.obj) [IsFinite g.hom]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0) :
    let U := I.obj.π.smoothLocus ⊓ g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus
    Smooth (U.ι ≫ I.obj.π) ∧ DenseRange U.ι := by
  intro U
  constructor
  · rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property.1
  · rw [DenseRange,U.range_ι]
    exact I.obj.π.dense_smoothLocus_of_perfectField.inter_of_isOpen_right
      (dense_preimage hc hd g dim) (g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus).isOpen
end Density

section Modification
variable {K : Type} [Field K] [CharZero K] {A X Z : Scheme.{0}} {π : A ⟶ Sp K}
    {ξ : X ⟶ Sp K} {i : Z ⟶ A} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ A}

/-- Resolve the reduced closure of the lifted open in the fibre product.
Quasi-projectivity is needed on the part, the comparison can be arbitrary.
The Cartesian square over U controls its *whole* inverse image. -/
theorem resolve_over [IsQuasiProjective ξ] (hp : P.Resolves i π p)
    (j : X ⟶ A) (wj : j ≫ π = ξ) (U : X.Opens)
    (hu : ∀ x ∈ U, j x ∈ range i) (hs : Smooth (U.ι ≫ ξ)) (hd : DenseRange U.ι) :
    ∃ (N : Resolution.Model (U.ι ≫ ξ)) (q : N.Y ⟶ X) (b : N.Y ⟶ P.Y),
      N.Resolves U.ι ξ q ∧ Surjective q ∧ b ≫ p = q ≫ j ∧ b ≫ P.π = N.π := by
  have := hp.projective
  have hsub : range (U.ι ≫ j) ⊆ range i := by
    rintro _ ⟨x, rfl⟩
    exact hu _ x.property
  let k := IsOpenImmersion.lift i (U.ι ≫ j) hsub
  have sq : IsPullback (k ≫ P.j) (𝟙 _) p (U.ι ≫ j) := by
    have h := (IsPullback.id_vert k).paste_horiz hp.isPullback
    rwa [show k ≫ i = U.ι ≫ j from IsOpenImmersion.lift_fac ..] at h
  let g := pullback.lift U.ι (k ≫ P.j) (by rw [sq.w, Category.id_comp])
  have cart : IsPullback g (𝟙 _) (pullback.fst j p) U.ι := by
    refine IsPullback.of_right ?_ (by rw [Category.id_comp]; exact pullback.lift_fst ..)
      (IsPullback.of_hasPullback j p).flip
    rw [show g ≫ pullback.snd j p = k ≫ P.j from pullback.lift_snd ..]
    exact sq
  have : IsOpenImmersion g := MorphismProperty.of_isPullback cart.flip inferInstance
  have := IsProjective.isQuasiProjective (pullback.fst j p)
  have eg : g ≫ pullback.fst j p ≫ ξ = U.ι ≫ ξ := by
    rw [← Category.assoc, cart.w, Category.id_comp]
  obtain ⟨_, _, N, c, _, _, r⟩ := resolve_reduced_closure g (pullback.fst j p ≫ ξ) eg hs
  have := r.projective
  let t := c ≫ g.imageι
  let q := t ≫ pullback.fst j p
  let b := t ≫ pullback.snd j p
  have comm : b ≫ p = q ≫ j := by
    unfold b q
    rw [Category.assoc t _ p, Category.assoc t _ j, pullback.condition]
  have hq : N.Resolves U.ι ξ q := by
    have pre : range g = pullback.fst j p ⁻¹' range U.ι := by
      simpa only [preimage_univ, image_univ] using Scheme.image_preimage_eq_of_isPullback cart.flip Set.univ
    refine N.resolves_of ?_ ?_ ?_
    · unfold q
      rw [Category.assoc]
      exact r.over
    · unfold q
      rw [← Category.assoc, show N.j ≫ t = g from r.comm, cart.w, Category.id_comp]
    · rw [← r.preimage, pre]
      exact Subset.rfl
  refine ⟨N, q, b, hq, surjective_of_resolves hq hd, comm, ?_⟩
  rw [← hp.over, ← Category.assoc, comm, Category.assoc, wj, hq.over]
end Modification

section Part
variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X}

/-- Same comparison on schemes and analytic points, including the points of
exceptional fibres. In particular the pointwise equality uses the original
atlas and does not pass to an auxiliary quotient. -/
structure Part (I : ComplexAtlas B) (J : ComplexAtlas R) (f : I.obj ⟶ J.obj)
    {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
    {p : P.Y ⟶ J.reduced.obj.X}
    (hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p) where
  g : I.obj ⟶ J.reduced.obj
  finite : IsFinite g.hom
  factors : g ≫ J.reductionObj = f
  U : I.obj.X.Opens
  good : U = I.obj.π.smoothLocus ⊓ g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus
  dense : DenseRange U.ι
  N : Resolution.Model (U.ι ≫ I.obj.π)
  q : N.Y ⟶ I.obj.X
  b : N.Y ⟶ P.Y
  resolves : N.Resolves U.ι I.obj.π q
  surj : Surjective q
  comm : b ≫ p = q ≫ g.hom
  overBase : b ≫ P.π = N.π

/-- The open and the modification are constructed before taking any periods. -/
theorem part_exists [IsAffine B.U] (hc : SaturatedConnected I) (hn : nnNormal B.U)
    (hd : 0 < topologicalKrullDim B.U) (f : I.obj ⟶ J.obj) [IsFinite f.hom]
    (hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0) :
    Nonempty (Part I J f hp) := by
  have : AlgebraicGeometry.IsReduced I.obj.X := by
    refine @isReduced_of_isReduced_stalk _ fun x ↦ ?_
    have : IsDomain (B.U.presheaf.stalk x) := (hn x).1
    infer_instance
  have : IsSFT I.obj.π := I.objFT
  have : IsQuasiProjective I.obj.π := IsQuasiProjective.of_affine I.obj.π
  obtain ⟨g,hg,hf,_⟩ := factor_finite (I := I) (J := J) f
  obtain ⟨hs,hu⟩ := comparison_open hc hd g dim
  let U := I.obj.π.smoothLocus ⊓ g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus
  have sub (x) (hx : x ∈ U) : g.hom x ∈ range J.reduced.obj.π.smoothLocus.ι := by
    rw [J.reduced.obj.π.smoothLocus.range_ι]
    exact hx.2
  obtain ⟨N,q,b,hq,hq',eq,wb⟩ := resolve_over hp g.hom g.over U sub hs hu
  exact ⟨⟨g,hg,hf,U,rfl,hu,N,q,b,hq,hq',eq,wb⟩⟩

namespace Part
variable {f : I.obj ⟶ J.obj} {hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p}
    (C : Part I J f hp)

abbrev W := C.q.an C.resolves.over ⁻¹' locus C.U.ι I.obj.π (Sp.pt (.id ℂ))

abbrev toAtlas : C.N.π.An (Sp.pt (.id ℂ)) → J.obj.ratPt := f.pt ∘ C.q.an C.resolves.over

/-- The prescribed map on the entire modification factors through the same
projective resolution on which the horizontal lifts were given. -/
theorem toAtlas_eq : C.toAtlas = (J.objPoints ∘ p.an hp.over) ∘ C.b.an C.overBase := by
  funext x
  have e := congrArg (fun k : I.obj ⟶ J.obj ↦ k.pt (C.q.an C.resolves.over x)) C.factors
  refine e.symm.trans ?_
  change J.objPoints (C.g.pt (C.q.an C.resolves.over x)) = J.objPoints (p.an hp.over (C.b.an C.overBase x))
  apply congrArg J.objPoints
  apply Subtype.ext
  change C.g.hom.pt (C.q.pt x.val) = p.pt (C.b.pt x.val)
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, C.comm]

/-- Exact point set of the isomorphism open on the finite comparison. -/
theorem mem_open (x : I.obj.ratPt) :
    x ∈ locus C.U.ι I.obj.π (Sp.pt (.id ℂ)) ↔
      x.val.support ∈ I.obj.π.smoothLocus ∧ x ∉ bad (I := I) J f := by
  have eq : J.objPoints.symm (f.pt x) = C.g.pt x := by
    apply J.objPoints.injective
    rw [Homeomorph.apply_symm_apply]
    exact congrArg (fun k : I.obj ⟶ J.obj ↦ k.pt x) C.factors.symm
  unfold bad Q478.Res.Glue.locus
  simp only [mem_ofPred_eq, not_not, eq, C.U.range_ι, J.reduced.obj.π.smoothLocus.range_ι]
  rw [C.good]
  rfl

/-- There is exactly one point of the modification over each smooth point
off `bad`. No assertion of finiteness over an exceptional centre is used. -/
theorem unique_fibre (x : I.obj.ratPt) (hx : x.val.support ∈ I.obj.π.smoothLocus)
    (hb : x ∉ bad (I := I) J f) : ∃! y, C.q.an C.resolves.over y = x := by
  obtain ⟨_,_,_,sur,inj,_⟩ := analytic_resolution C.resolves (Sp.pt (.id ℂ)) C.dense
  obtain ⟨y,hy⟩ := sur x
  have hm := (C.mem_open x).mpr ⟨hx,hb⟩
  exact ⟨y,hy,fun z hz ↦ inj (show C.q.an C.resolves.over z ∈ _ by rwa [hz])
    (show C.q.an C.resolves.over y ∈ _ by rwa [hy]) (hz.trans hy.symm)⟩

/-- Finiteness of the original period is used only on the full preimage of
the isomorphism open. The period itself is defined everywhere. -/
theorem fibres [IsFinite f.hom] {D : Type*} {period : J.obj.ratPt → D}
    (hf : ∀ d, (period ⁻¹' {d}).Finite) :
    IsOpen C.W ∧ Dense C.W ∧ ∀ d, (C.W ∩ (period ∘ C.toAtlas) ⁻¹' {d}).Finite ∧
      _root_.IsDiscrete (C.W ∩ (period ∘ C.toAtlas) ⁻¹' {d}) := by
  have := IsQuasiProjective.isSeparated C.N.π
  obtain ⟨ho,_,_,_,inj,hd⟩ := analytic_resolution C.resolves (Sp.pt (.id ℂ)) C.dense
  refine ⟨ho.preimage (C.q.continuous_an C.resolves.over),hd,fun d ↦ ?_⟩
  have fin : (C.W ∩ (period ∘ C.toAtlas) ⁻¹' {d}).Finite := by
    apply Set.Finite.of_finite_image (f := C.q.an C.resolves.over) _ (inj.mono inter_subset_left)
    apply ((hf d).preimage' (f := f.pt) (fun y _ ↦ Set.finite_coe_iff.mp (f.finite_pointsFiber y))).subset
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2
  exact ⟨fin,fin.isDiscrete⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {M : Model V}
    {period : J.obj.ratPt → Set (Fil V)}

/-- Pull the lifts back over every point, including the exceptional locus. -/
theorem generic [IsFinite f.hom] (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over)) :
    GenericPeriod M (period ∘ C.toAtlas) C.W := by
  obtain ⟨ho,hd,hfin⟩ := C.fibres hf
  refine ⟨?_,ho,hd,hfin⟩
  rw [C.toAtlas_eq]
  exact hl.pull_along C.b C.overBase
end Part

/-- The dense full-rank open for a finite comparison part of §6. -/
theorem isolated_comparison {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {period : J.obj.ratPt → Set (Fil V)}
    [IsAffine B.U] (hc : SaturatedConnected I) (hn : nnNormal B.U)
    (hd : 0 < topologicalKrullDim B.U) (f : I.obj ⟶ J.obj) [IsFinite f.hom]
    (hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over)) :
    ∃ C : Part I J f hp, GenericPeriod M (period ∘ C.toAtlas) C.W ∧
      ∃ D : Set (C.N.π.An (Sp.pt (.id ℂ))), D.Nonempty ∧ IsOpen D ∧ Dense D ∧ D ⊆ C.W ∧
        ∀ y ∈ D, ∃ (n : ℕ) (c : Analytic.Chart (C.N.π.An (Sp.pt (.id ℂ))) (Cn n)),
          y ∈ c.source ∧ ∃ u : Cn n → Fil V,
            M.Lifts ((period ∘ C.toAtlas) ∘ c.symm) u (c y) ∧ invisible u (c y) = ⊥ := by
  obtain ⟨C⟩ := part_exists hc hn hd f hp dim
  have hG := C.generic hf hl
  obtain ⟨D,ho,hD,hw,hr⟩ := hG.full_rank_open
  have : Nonempty I.obj.X := hc.1
  have := C.surj
  have : Nonempty C.N.Y := C.q.surjective.denseRange.nonempty
  have := IsQuasiProjective.locallyOfFiniteType C.N.π
  have : Nonempty (C.N.π.An (Sp.pt (.id ℂ))) := (C.N.π.denseRange_anSupport _).nonempty
  exact ⟨C,hG,D,hD.nonempty,ho,hD,hw,hr⟩
end Part
#print axioms dense_preimage
#print axioms resolve_over
#print axioms part_exists
#print axioms Part.unique_fibre
#print axioms Part.fibres
#print axioms isolated_comparison
end Positive.TheoremSix.Isolated
end
