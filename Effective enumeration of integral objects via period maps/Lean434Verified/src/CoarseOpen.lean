import CoarseAction
import PositiveNormCover

/-!
# Cartesian coarse opens on a normalized chart

An open in the chart contained in `U` lifts to the relative normalization
without changing its domain. Hence the action can already be restricted on
`W` (or on `U`), before passing to the normalization.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace Positive.Active
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 3500
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S}

section Schemes
variable {W T Z O : Scheme.{0}} {v : T ⟶ W} {g : T ⟶ O} {q : W ⟶ Z} {j : O ⟶ Z}

/-- Surjectivity on the coarse open only needs coverage of its image. -/
theorem coarse_surjective_of_cartesian (pb : IsPullback v g q j)
    (hcov : Set.range j ⊆ Set.range q) : Surjective g := by
  rw [surjective_iff]
  intro y
  have hy : y ∈ Set.range (pullback.snd q j) := by
    rw [Scheme.Pullback.range_snd]
    exact hcov (Set.mem_range_self y)
  rw [← pb.isoPullback_inv_snd] at hy
  obtain ⟨z, hz⟩ := hy
  exact ⟨pb.isoPullback.inv z, hz⟩

/-- Avoiding the image of the bad locus controls the entire inverse image. -/
theorem coarse_range_of_avoid (U : W.Opens) (w : v ≫ q = g ≫ j)
    (havoid : Disjoint (Set.range j) (q '' (U : Set W)ᶜ)) :
    Set.range v ⊆ Set.range U.ι := by
  rw [U.range_ι]
  rintro _ ⟨x, rfl⟩
  by_contra h
  apply Set.disjoint_left.mp havoid _ (show q (v x) ∈ q '' (U : Set W)ᶜ from ⟨_, h, rfl⟩)
  exact ⟨g x, by rw [← Scheme.Hom.comp_apply, ← w, Scheme.Hom.comp_apply]⟩

/-- The original open is an open subscheme of its relative normalization.
The identity leg records the isomorphism over the open. -/
theorem coarse_normalization_square (U : W.Opens) [QuasiCompact U.ι]
    (hv : Set.range v ⊆ Set.range U.ι) :
    ∃ u : T ⟶ U.ι.normalization, u ≫ U.ι.fromNormalization = v ∧
      IsPullback u (𝟙 T) U.ι.fromNormalization v := by
  let r := IsOpenImmersion.lift U.ι v hv
  have hr : r ≫ U.ι = v := IsOpenImmersion.lift_fac ..
  have hi : IsIso (pullback.snd U.ι.fromNormalization v) := by
    rw [← hr]
    exact shrink_snd_iso r (norm_open U.ι)
  let e := (asIso (pullback.snd U.ι.fromNormalization v)).symm
  let u := e.hom ≫ pullback.fst U.ι.fromNormalization v
  have he : e.hom ≫ pullback.snd U.ι.fromNormalization v = 𝟙 T := e.hom_inv_id
  have hu : u ≫ U.ι.fromNormalization = v := by
    unfold u
    rw [Category.assoc, pullback.condition, ← Category.assoc, he, Category.id_comp]
  exact ⟨u, hu, IsPullback.of_iso_pullback ⟨by rw [hu, Category.id_comp]⟩ e rfl he⟩

/-- Lift a coarse Cartesian square on `W` to one on its normalization.
The backwards map on `W` suffices. No action on the normalization is needed. -/
theorem coarse_lift_of_cartesian (U : W.Opens) [QuasiCompact U.ι] [IsOpenImmersion j]
    {a : W ⟶ D.U} (pb : IsPullback v g q j)
    (hcov : Set.range j ⊆ Set.range q)
    (havoid : Disjoint (Set.range j) (q '' (U : Set W)ᶜ)) (ha : HasAction D a q) :
    ∃ u : T ⟶ U.ι.normalization, u ≫ U.ι.fromNormalization = v ∧
      IsPullback u g (U.ι.fromNormalization ≫ q) j ∧
      IsOpenImmersion u ∧ Surjective g ∧
      Set.range (u ≫ U.ι.fromNormalization) ⊆ Set.range U.ι ∧
      HasAction D ((u ≫ U.ι.fromNormalization) ≫ a) g := by
  have hv := coarse_range_of_avoid U pb.w havoid
  obtain ⟨u, hu, sq⟩ := coarse_normalization_square U hv
  have pb' := sq.paste_vert pb
  rw [Category.id_comp] at pb'
  refine ⟨u, hu, pb', MorphismProperty.of_isPullback (P := @IsOpenImmersion) pb'.flip
    inferInstance, coarse_surjective_of_cartesian pb hcov, ?_⟩
  rw [hu]
  exact ⟨hv, hasAction_of_cartesian pb ha⟩

/-- Every open inside `U` stays open in the normalization. -/
theorem coarse_open_lift (U : W.Opens) [QuasiCompact U.ι] [IsOpenImmersion v]
    (hv : Set.range v ⊆ Set.range U.ι) :
    ∃ u : T ⟶ U.ι.normalization, u ≫ U.ι.fromNormalization = v ∧ IsOpenImmersion u := by
  obtain ⟨u, hu, sq⟩ := coarse_normalization_square U hv
  exact ⟨u, hu, MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance⟩

/-- A dense original open implies that the normalization misses no point. -/
theorem coarse_normalization_surjective (U : W.Opens) [QuasiCompact U.ι]
    [IsDominant U.ι] : Surjective U.ι.fromNormalization := by
  have hd : IsDominant (U.ι.toNormalization ≫ U.ι.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  have := IsDominant.of_comp U.ι.toNormalization U.ι.fromNormalization
  rw [surjective_iff]
  intro x
  exact U.ι.fromNormalization.isClosedMap.isClosed_range.closure_subset
    (U.ι.fromNormalization.denseRange x)

end Schemes

section Charts
variable {W Z O : SchFT ℂ} {a : W.X ⟶ D.U}

/-- Form the inverse image as a finite type complex scheme. -/
theorem coarse_pullback (q : W ⟶ Z) (j : O ⟶ Z) :
    ∃ (T : SchFT ℂ) (v : T ⟶ W) (g : T ⟶ O), IsPullback v.hom g.hom q.hom j.hom := by
  let v := pullback.fst q.hom j.hom
  let g := pullback.snd q.hom j.hom
  have : IsSFT (v ≫ W.π) := by unfold v; infer_instance
  let T : SchFT ℂ := ⟨_, v ≫ W.π⟩
  have hg : g ≫ O.π = T.π := by
    change g ≫ O.π = v ≫ W.π
    rw [← j.over, ← Category.assoc, ← q.over, ← Category.assoc]
    exact congrArg (· ≫ Z.π) (pullback.condition (f := q.hom) (g := j.hom)).symm
  exact ⟨T, ⟨v, rfl⟩, ⟨g, hg⟩, IsPullback.of_hasPullback q.hom j.hom⟩

variable (U : W.X.Opens) [QuasiCompact U.ι] [IsFinite U.ι.fromNormalization]

/-- The `ChartData.of_orbit` inputs over a coarse open on `W`. The same
scheme gives both Cartesian squares, so local lifts can use either one. -/
theorem coarseOpen_of_chart (q : W ⟶ Z) (j : O ⟶ Z) [IsOpenImmersion j.hom]
    (hx : HasAction D a W.π)
    (hinv : hx.choose ≫ q.hom = pullback.snd D.t a ≫ q.hom)
    (hcov : Set.range j.hom ⊆ Set.range q.hom)
    (havoid : Disjoint (Set.range j.hom) (q.hom '' (U : Set W.X)ᶜ)) :
    ∃ (T : SchFT ℂ) (u : T ⟶ normScheme W U) (g : T ⟶ O),
      IsOpenImmersion u.hom ∧ Surjective g.hom ∧
      Set.range (u ≫ normMap W U).hom ⊆ Set.range U.ι ∧
      HasAction D ((u ≫ normMap W U).hom ≫ a) g.hom ∧
      IsPullback (u ≫ normMap W U).hom g.hom q.hom j.hom ∧
      IsPullback u.hom g.hom (normMap W U ≫ q).hom j.hom := by
  obtain ⟨T, v, g, pb⟩ := coarse_pullback q j
  have ha : HasAction D a q.hom := ⟨hx.choose, hinv, hx.choose_spec.2⟩
  obtain ⟨u, hu, sq, ho, hs, hr, h⟩ := coarse_lift_of_cartesian U pb hcov havoid ha
  have hOver : u ≫ (normScheme W U).π = T.π := by
    change u ≫ U.ι.fromNormalization ≫ W.π = T.π
    rw [← Category.assoc, hu, v.over]
  refine ⟨T, ⟨u, hOver⟩, g, ho, hs, hr, h, ?_, sq⟩
  change IsPullback (u ≫ U.ι.fromNormalization) g.hom q.hom j.hom
  rw [hu]
  exact pb

/-- The coarse map may instead live only on `U`. Its invariance is checked
on the action already supplied on `U` by `ChartStep`. No boundary avoidance,
global coarse map, or action on the normalization is required. -/
theorem coarseOpen_of_smooth (q : U.toScheme ⟶ Z.X) (hq : q ≫ Z.π = U.ι ≫ W.π)
    (j : O ⟶ Z) [IsOpenImmersion j.hom] (hy : HasAction D (U.ι ≫ a) (U.ι ≫ W.π))
    (hinv : hy.choose ≫ q = pullback.snd D.t (U.ι ≫ a) ≫ q)
    (hcov : Set.range j.hom ⊆ Set.range q) :
    ∃ (T : SchFT ℂ) (u : T ⟶ normScheme W U) (g : T ⟶ O),
      IsOpenImmersion u.hom ∧ Surjective g.hom ∧
      Set.range (u ≫ normMap W U).hom ⊆ Set.range U.ι ∧
      HasAction D ((u ≫ normMap W U).hom ≫ a) g.hom ∧
      ∃ v : T.X ⟶ U.toScheme, v ≫ U.ι = (u ≫ normMap W U).hom ∧
        IsPullback v g.hom q j.hom := by
  have : IsSFT (U.ι ≫ W.π) := by constructor
  let A : SchFT ℂ := ⟨_, U.ι ≫ W.π⟩
  let p : A ⟶ Z := ⟨q, hq⟩
  obtain ⟨T, v, g, pb⟩ := coarse_pullback p j
  have hv : IsOpenImmersion v.hom :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) pb.flip inferInstance
  have hr : Set.range (v.hom ≫ U.ι) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨v.hom x, rfl⟩
  obtain ⟨u, hu, ho⟩ := coarse_open_lift U hr
  have hOver : u ≫ (normScheme W U).π = T.π := by
    change u ≫ U.ι.fromNormalization ≫ W.π = T.π
    rw [← Category.assoc, hu, Category.assoc]
    exact v.over
  have ha : HasAction D (U.ι ≫ a) q := ⟨hy.choose, hinv, hy.choose_spec.2⟩
  refine ⟨T, ⟨u, hOver⟩, g, ho, coarse_surjective_of_cartesian pb hcov, ?_, ?_,
    v.hom, hu.symm, pb⟩
  · change Set.range (u ≫ U.ι.fromNormalization) ⊆ Set.range U.ι
    rw [hu]
    exact hr
  · change HasAction D ((u ≫ U.ι.fromNormalization) ≫ a) g.hom
    rw [hu, Category.assoc]
    exact hasAction_of_cartesian pb ha

/-- Coarse space of the normalization itself. Only invariance of the given
backwards map and the two image conditions are needed. -/
theorem coarseOpen_of_normalized (q : normScheme W U ⟶ Z) (j : O ⟶ Z)
    [IsOpenImmersion j.hom]
    (he : ∃ h : pullback D.t (U.ι.fromNormalization ≫ a) ⟶ U.ι.normalization, Etale h ∧
      h ≫ U.ι.fromNormalization ≫ W.π =
        pullback.snd D.t (U.ι.fromNormalization ≫ a) ≫ U.ι.fromNormalization ≫ W.π ∧
      h ≫ U.ι.fromNormalization ≫ a = pullback.fst D.t (U.ι.fromNormalization ≫ a) ≫ D.s)
    (hinv : he.choose ≫ q.hom = pullback.snd D.t (U.ι.fromNormalization ≫ a) ≫ q.hom)
    (hcov : Set.range j.hom ⊆ Set.range q.hom)
    (havoid : Disjoint (Set.range j.hom)
      (q.hom '' ((normMap W U).hom ⁻¹' (U : Set W.X)ᶜ))) :
    ∃ (T : SchFT ℂ) (u : T ⟶ normScheme W U) (g : T ⟶ O),
      IsOpenImmersion u.hom ∧ Surjective g.hom ∧
      Set.range (u ≫ normMap W U).hom ⊆ Set.range U.ι ∧
      HasAction D ((u ≫ normMap W U).hom ≫ a) g.hom ∧
      IsPullback u.hom g.hom q.hom j.hom := by
  obtain ⟨T, u, g, pb⟩ := coarse_pullback q j
  refine ⟨T, u, g, MorphismProperty.of_isPullback (P := @IsOpenImmersion) pb.flip
    inferInstance, coarse_surjective_of_cartesian pb hcov, ?_,
    hasAction_of_cartesian_of_normalized pb he hinv, pb⟩
  rw [U.range_ι]
  rintro _ ⟨x, rfl⟩
  by_contra h
  exact Set.disjoint_left.mp havoid (Set.mem_range_self (g.hom x))
    ⟨u.hom x, h, by rw [← Scheme.Hom.comp_apply, pb.w, Scheme.Hom.comp_apply]⟩

end Charts

section Models
variable {N X W Z T O : Scheme.{0}} {u : T ⟶ N} {d : N ⟶ X} {p : N ⟶ W}
    {c : X ⟶ Z} {g : T ⟶ O} {j : O ⟶ Z} {v : T ⟶ X}

/-- A monomorphism from the normalization into the atlas suffices to
recover the Cartesian square for the normalization. -/
theorem coarse_cartesian_of_mono [Mono d] (pb : IsPullback (u ≫ d) g c j) :
    IsPullback u g (d ≫ c) j := by
  have sq : IsPullback u (𝟙 T) d (u ≫ d) :=
    IsPullback.of_vert_isIso_mono ⟨by rw [Category.id_comp]⟩
  simpa only [Category.id_comp] using sq.paste_vert pb

/-- Étaleness is only required on an open in the atlas containing the
preimage of the chosen coarse open. -/
theorem coarse_etale_of_cartesian (pb : IsPullback v g c j) [IsOpenImmersion j]
    (V : X.Opens) [Etale (V.ι ≫ c)]
    (havoid : Disjoint (Set.range j) (c '' (V : Set X)ᶜ)) : Etale g := by
  have hv : IsOpenImmersion v :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) pb.flip inferInstance
  have hr := coarse_range_of_avoid V pb.w havoid
  let k := IsOpenImmersion.lift V.ι v hr
  have hk : k ≫ V.ι = v := IsOpenImmersion.lift_fac ..
  have : IsOpenImmersion (k ≫ V.ι) := by rw [hk]; infer_instance
  have := IsOpenImmersion.of_comp k V.ι
  have : Etale (g ≫ j) := by
    rw [← pb.w, ← hk, Category.assoc]
    infer_instance
  exact Etale.of_comp g j

/-- The dense open where the atlas is étale already detects density of the
Cartesian window. No irreducibility of the atlas is needed. -/
theorem coarse_dense_of_cartesian (pb : IsPullback v g c j) [IsDominant j]
    (V : X.Opens) [IsDominant V.ι] (hop : IsOpenMap (V.ι ≫ c)) : DenseRange v := by
  have h : Dense ((V.ι ≫ c) ⁻¹' Set.range j) := Dense.preimage j.denseRange hop
  have hsub : V.ι '' ((V.ι ≫ c) ⁻¹' Set.range j) ⊆ Set.range v := by
    rintro _ ⟨x, hx, rfl⟩
    have hy : V.ι x ∈ Set.range (pullback.fst c j) := by
      rw [Scheme.Pullback.range_fst]
      exact hx
    rw [← pb.isoPullback_inv_fst] at hy
    obtain ⟨z, hz⟩ := hy
    exact ⟨pb.isoPullback.inv z, hz⟩
  exact (V.ι.denseRange.dense_image V.ι.continuous h).mono hsub

/-- Data for a Cartesian coarse model. The normalization need only map
monomorphically to the atlas. Both bad loci are tested downstairs. -/
theorem coarse_model_of_cartesian [Mono d] [IsOpenImmersion j] [IsDominant j]
    (pb : IsPullback (u ≫ d) g c j) (p : N ⟶ W) (U : W.Opens)
    (V : X.Opens) [IsDominant V.ι] [Etale (V.ι ≫ c)]
    (hcov : Set.range j ⊆ Set.range c)
    (hbad : Disjoint (Set.range j) (c '' (V : Set X)ᶜ))
    (havoid : Disjoint (Set.range j) ((d ≫ c) '' (p ⁻¹' (U : Set W)ᶜ))) :
    IsOpenImmersion u ∧ Surjective g ∧ Etale g ∧
      Set.range (u ≫ p) ⊆ Set.range U.ι ∧ DenseRange (u ≫ d) := by
  have sq := coarse_cartesian_of_mono pb
  refine ⟨MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance,
    coarse_surjective_of_cartesian pb hcov, coarse_etale_of_cartesian pb V hbad, ?_,
    coarse_dense_of_cartesian pb V (V.ι ≫ c).isOpenMap⟩
  rw [U.range_ι]
  rintro _ ⟨x, rfl⟩
  by_contra h
  exact Set.disjoint_left.mp havoid (Set.mem_range_self (g x))
    ⟨u x, h, by rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]⟩

end Models

section Geometric
variable {W Z : SchFT ℂ} {a : W.X ⟶ D.U} (U : W.X.Opens)

/-- A geometric arrow to the smooth chart forces the source to be smooth.
The graph is monic by the closed immersion hypothesis of `ChartStep`. -/
theorem coarse_avoid_of_geometric (q : W ⟶ Z) [Mono (prod.lift W.π a)]
    (hy : HasAction D (U.ι ≫ a) (U.ι ≫ W.π))
    (geo : ∀ (L : Type) [Field L] [IsAlgClosed L] (x : Spec (.of L) ⟶ U.toScheme)
      (y : Spec (.of L) ⟶ W.X), x ≫ U.ι ≫ q.hom = y ≫ q.hom →
      ∃ r : Spec (.of L) ⟶ D.R, r ≫ D.s = y ≫ a ∧ r ≫ D.t = x ≫ U.ι ≫ a) :
    Disjoint (Set.range (U.ι ≫ q.hom)) (q.hom '' (U : Set W.X)ᶜ) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hybad, hxy⟩
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := U.ι ≫ q.hom) (g := q.hom) x y hxy.symm
  let X := pullback (U.ι ≫ q.hom) q.hom
  let L := AlgebraicClosure (X.residueField z)
  let i : Spec (.of L) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap (X.residueField z) L)) ≫
    X.fromSpecResidueField z
  have hi : i default = z := Scheme.fromSpecResidueField_apply z
    (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField z) L)) default)
  let b := i ≫ pullback.fst (U.ι ≫ q.hom) q.hom
  let e := i ≫ pullback.snd (U.ι ≫ q.hom) q.hom
  have hw : b ≫ U.ι ≫ q.hom = e ≫ q.hom := by
    unfold b e
    rw [Category.assoc i, Category.assoc i, pullback.condition]
  obtain ⟨r, hs, ht⟩ := geo L b e hw
  let l := pullback.lift r b ht
  have hπ : b ≫ U.ι ≫ W.π = e ≫ W.π := by
    rw [← q.over, ← Category.assoc U.ι, ← Category.assoc b, hw, Category.assoc]
  have hl : (l ≫ hy.choose) ≫ U.ι = e := by
    apply (cancel_mono (prod.lift W.π a)).mp
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, hy.choose_spec.1, l,
        pullback.lift_snd_assoc, hπ]
    · simp only [Category.assoc, prod.lift_snd, hy.choose_spec.2, l,
        pullback.lift_fst_assoc, hs]
  apply hybad
  rw [← U.range_ι]
  refine ⟨(l ≫ hy.choose) default, ?_⟩
  rw [← Scheme.Hom.comp_apply, hl]
  unfold e
  rw [Scheme.Hom.comp_apply, hi, hz]

/-- A locally quasi-finite image of a dense parameter scheme cannot have
zero dimension when the original chart has positive dimension. -/
theorem coarse_positive_dimension {T O : SchFT ℂ} (v : T ⟶ W) (g : T ⟶ O)
    [LocallyQuasiFinite g.hom] (hv : DenseRange v.hom)
    (hd : 0 < topologicalKrullDim W.X) : 0 < topologicalKrullDim O.X := by
  by_contra! h
  have := LocallyOfFiniteType.jacobsonSpace W.π
  have := IsLocallyArtinian.of_topologicalKrullDim_le_zero h
  have := IsLocallyArtinian.of_locallyQuasiFinite g.hom
  have := QuasiCompact.compactSpace_of_compactSpace T.π
  have : Finite T.X := finite_of_compact_of_discrete
  have hf := Set.finite_range v.hom
  have hc : IsClosed (Set.range v.hom) := by
    rw [← (Set.range v.hom).biUnion_of_singleton]
    apply hf.isClosed_biUnion
    rintro _ ⟨x, rfl⟩
    exact v.hom.closePoints_subset_preimage_closedPoints
      (show x ∈ closedPoints T.X from isClosed_singleton)
  have hr : Set.range v.hom = Set.univ := hc.closure_eq.symm.trans hv.closure_range
  have : DiscreteTopology W.X := JacobsonSpace.discreteTopology (hf.subset (by rw [hr]; simp))
  exact hd.not_ge (topologicalKrullDim_zero_of_discreteTopology W.X)

/-- Covering the image of a dense smooth open makes its inverse image dense. -/
theorem coarse_dense_of_cover [IsDominant U.ι] {T O : SchFT ℂ} {q : W ⟶ Z}
    {v : T ⟶ W} {g : T ⟶ O} {j : O ⟶ Z} (pb : IsPullback v.hom g.hom q.hom j.hom)
    (hc : Set.range (U.ι ≫ q.hom) ⊆ Set.range j.hom) : DenseRange v.hom := by
  apply Dense.mono _ (show Dense (Set.range U.ι) from U.ι.denseRange)
  rintro _ ⟨x, rfl⟩
  have hy : U.ι x ∈ Set.range (pullback.fst q.hom j.hom) := by
    rw [Scheme.Pullback.range_fst]
    exact hc (Set.mem_range_self x)
  rw [← pb.isoPullback_inv_fst] at hy
  obtain ⟨z, hz⟩ := hy
  exact ⟨pb.isoPullback.inv z, hz⟩

/-- The image of the smooth chart gives a dense coarse open and both
Cartesian squares. No global surjectivity or boundary assumption is used. -/
theorem coarseOpen_of_geometric [QuasiCompact U.ι] [IsFinite U.ι.fromNormalization]
    [IsDominant U.ι] (q : W ⟶ Z) [IsDominant q.hom] [Etale (U.ι ≫ q.hom)]
    [Mono (prod.lift W.π a)] (hx : HasAction D a W.π)
    (hy : HasAction D (U.ι ≫ a) (U.ι ≫ W.π))
    (hinv : hx.choose ≫ q.hom = pullback.snd D.t a ≫ q.hom)
    (geo : ∀ (L : Type) [Field L] [IsAlgClosed L] (x : Spec (.of L) ⟶ U.toScheme)
      (y : Spec (.of L) ⟶ W.X), x ≫ U.ι ≫ q.hom = y ≫ q.hom →
      ∃ r : Spec (.of L) ⟶ D.R, r ≫ D.s = y ≫ a ∧ r ≫ D.t = x ≫ U.ι ≫ a) :
    ∃ (O : SchFT ℂ) (j : O ⟶ Z) (T : SchFT ℂ) (u : T ⟶ normScheme W U) (g : T ⟶ O),
      IsOpenImmersion j.hom ∧ DenseRange j.hom ∧ Set.range j.hom = Set.range (U.ι ≫ q.hom) ∧
      IsOpenImmersion u.hom ∧ Surjective g.hom ∧ Etale g.hom ∧
      Set.range (u ≫ normMap W U).hom ⊆ Set.range U.ι ∧
      HasAction D ((u ≫ normMap W U).hom ≫ a) g.hom ∧
      IsPullback (u ≫ normMap W U).hom g.hom q.hom j.hom ∧
      IsPullback u.hom g.hom (normMap W U ≫ q).hom j.hom := by
  let V : Z.X.Opens := ⟨Set.range (U.ι ≫ q.hom), (U.ι ≫ q.hom).isOpenMap.isOpen_range⟩
  have : IsSFT (V.ι ≫ Z.π) := by constructor
  let O : SchFT ℂ := ⟨_, V.ι ≫ Z.π⟩
  let j : O ⟶ Z := ⟨V.ι, rfl⟩
  have hj : IsOpenImmersion j.hom := by change IsOpenImmersion V.ι; infer_instance
  have hr : Set.range j.hom = Set.range (U.ι ≫ q.hom) := V.range_ι
  have hd : DenseRange j.hom := by
    change Dense (Set.range j.hom)
    rw [hr]
    exact (U.ι ≫ q.hom).denseRange
  have hcov : Set.range j.hom ⊆ Set.range q.hom := by
    rw [hr]
    rintro _ ⟨x, rfl⟩
    exact ⟨U.ι x, rfl⟩
  have havoid : Disjoint (Set.range j.hom) (q.hom '' (U : Set W.X)ᶜ) := by
    rw [hr]
    exact coarse_avoid_of_geometric U q hy geo
  obtain ⟨T, u, g, ho, hs, hu, ha, pb, sq⟩ := coarseOpen_of_chart U q j hx hinv hcov havoid
  exact ⟨O, j, T, u, g, hj, hd, hr, ho, hs, coarse_etale_of_cartesian pb U havoid,
    hu, ha, pb, sq⟩

end Geometric

#print axioms coarseOpen_of_chart
#print axioms coarseOpen_of_smooth
#print axioms coarseOpen_of_normalized
#print axioms coarse_model_of_cartesian
#print axioms coarse_avoid_of_geometric
#print axioms coarse_positive_dimension
#print axioms coarse_dense_of_cover
#print axioms coarseOpen_of_geometric
end
end Positive.Active
