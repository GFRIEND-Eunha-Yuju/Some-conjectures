import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import Mathlib.RingTheory.Etale.Descent
import Mathlib.AlgebraicGeometry.Normalization

/-! # Pointwise descent of smoothness under extension of scalars

At a specified prime of a flat base change the map on local rings is faithfully flat.
It therefore reflects both vanishing of the first cotangent homology and freeness of the
finite module of differentials. This does not require a separable field extension.

For relative normalization we transport the usual comparison to a specified cartesian
square, keeping track of both maps. Its invertibility is used only for smooth base change.
-/

open AlgebraicGeometry CategoryTheory Limits TensorProduct

namespace Positive.Whole

universe w

section Local

variable {A B : Type w} [CommRing A] [CommRing B] [Algebra A B]

private theorem notMem_support_tensor_iff {M : Type w} [AddCommGroup M] [Module A M]
    (p : PrimeSpectrum A) : p ∉ Module.support A M ↔
      Subsingleton (Localization.AtPrime p.asIdeal ⊗[A] M) := by
  rw [Module.notMem_support_iff]
  exact (IsLocalizedModule.iso p.asIdeal.primeCompl
    (TensorProduct.mk A (Localization.AtPrime p.asIdeal) M 1)).subsingleton_congr

set_option backward.isDefEq.respectTransparency false in
private theorem descend_cotangent_conditions [Module.Flat A B]
    {M N : Type w} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A N] (q : PrimeSpectrum B)
    (hM : q ∉ Module.support B (B ⊗[A] M)) (hN : q ∈ Module.freeLocus B (B ⊗[A] N)) :
    let p := PrimeSpectrum.comap (algebraMap A B) q
    p ∉ Module.support A M ∧ p ∈ Module.freeLocus A N := by
  let p := PrimeSpectrum.comap (algebraMap A B) q
  let Ap := Localization.AtPrime p.asIdeal
  let Bq := Localization.AtPrime q.asIdeal
  let alg : Algebra Ap Bq :=
    (Localization.localRingHom p.asIdeal q.asIdeal (algebraMap A B) rfl).toAlgebra
  have : IsScalarTower A Ap Bq := IsScalarTower.of_algebraMap_eq'
    (by simp [Ap, Bq, alg, RingHom.algebraMap_toAlgebra, Localization.localRingHom,
      ← IsScalarTower.algebraMap_eq])
  have : IsLocalHom (algebraMap Ap Bq) :=
    Localization.isLocalHom_localRingHom p.asIdeal q.asIdeal (algebraMap A B) rfl
  have : Module.Flat Ap Bq := RingHom.flat_algebraMap_iff.mp
    ((RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat A B)).localRingHom
      q.asIdeal p.asIdeal rfl)
  have : Module.FaithfullyFlat Ap Bq := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let e (P : Type w) [AddCommGroup P] [Module A P] :=
    AlgebraTensorModule.cancelBaseChange A Ap Bq Bq P ≪≫ₗ
      (AlgebraTensorModule.cancelBaseChange A B Bq Bq P).symm
  constructor
  · rw [notMem_support_tensor_iff] at hM ⊢
    have := (e M).subsingleton_congr.mpr hM
    exact Module.FaithfullyFlat.lTensor_reflects_triviality Ap Bq (Ap ⊗[A] M)
  · rw [Module.mem_freeLocus_iff_tensor _ Bq] at hN
    rw [Module.mem_freeLocus_iff_tensor _ Ap]
    have := Module.Flat.of_linearEquiv (e N)
    have := Module.Flat.of_flat_tensorProduct Ap (Ap ⊗[A] N) Bq
    exact Module.free_of_flat_of_isLocalRing

end Local

section Affine

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (K F A : Type w) [CommRing K] [CommRing F] [CommRing A]
  [Algebra K F] [Algebra K A] [Module.Flat K F]

/-- The flat base change isomorphism on H₁, linear over the whole tensor algebra. -/
private noncomputable def tensorH1Equiv :
    (F ⊗[K] A) ⊗[A] Algebra.H1Cotangent K A ≃ₗ[F ⊗[K] A]
      Algebra.H1Cotangent F (F ⊗[K] A) := by
  let B := F ⊗[K] A
  let f := LinearMap.liftBaseChange B (Algebra.H1Cotangent.map K F A B)
  let e := Algebra.IsPushout.cancelBaseChange K F A B (Algebra.H1Cotangent K A)
  let g := Algebra.tensorH1CotangentOfFlat K A F
  refine LinearEquiv.ofBijective f ?_
  have he : ∀ x, f (e.symm x) = g x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t m =>
      dsimp only [e, f, g]
      rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, LinearMap.liftBaseChange_tmul,
        Algebra.tensorH1CotangentOfFlat_tmul, algebraMap_smul]
  have hfg : ⇑f = ⇑g ∘ ⇑e := funext fun x ↦ by simpa using he (e x)
  rw [hfg]
  exact g.bijective.comp e.bijective

private theorem smooth_comap_tensor [Algebra.FiniteType K A] (q : PrimeSpectrum (F ⊗[K] A))
    (hq : q ∈ Algebra.smoothLocus F (F ⊗[K] A)) :
    PrimeSpectrum.comap (algebraMap A (F ⊗[K] A)) q ∈ Algebra.smoothLocus K A := by
  rw [Algebra.smoothLocus_eq_compl_support_inter] at hq ⊢
  obtain ⟨hm, hn⟩ := hq
  rw [← Module.freeLocus_congr (KaehlerDifferential.tensorKaehlerEquiv K F A (F ⊗[K] A))] at hn
  let eA : F ⊗[K] A ≃ₐ[A] A ⊗[K] F :=
    .ofRingEquiv (f := Algebra.TensorProduct.comm K F A) <| by simp [RingHom.algebraMap_toAlgebra]
  have : Module.Flat A (F ⊗[K] A) := Module.Flat.of_linearEquiv eA.toLinearEquiv
  refine descend_cotangent_conditions (M := Algebra.H1Cotangent K A) q ?_ hn
  rw [Set.mem_compl_iff, Module.notMem_support_iff'] at hm
  rw [Module.notMem_support_iff']
  intro m
  let e := tensorH1Equiv K F A
  obtain ⟨r, hr, he⟩ := hm (e m)
  exact ⟨r, hr, e.injective (by rw [map_smul, he, map_zero])⟩

end Affine

private theorem smoothAt_sp_iff {K A : Type w} [CommRing K] [CommRing A] [Algebra K A]
    (x : Sp A) (h : (Sp.map (algebraMap K A)).FPAt x) :
    (Sp.map (algebraMap K A)).SmoothAt x ↔ (x : PrimeSpectrum A) ∈ Algebra.smoothLocus K A := by
  rw [Scheme.Hom.smoothAt_affine_iff, and_iff_right h, Sp.map_pt, Sp.toRingHom_pt]
  let := ((Sp A).ptOs x).toRingHom.toAlgebra
  let := (((Sp A).ptOs x).toRingHom.comp (algebraMap K A)).toAlgebra
  have : IsScalarTower K A ((Sp A).Os x) := .of_algebraMap_eq' rfl
  let p : PrimeSpectrum A := x
  have : IsLocalization.AtPrime ((Sp A).Os x) p.asIdeal := Sp.isLocalization_ptOs x
  exact Algebra.FormallySmooth.iff_of_equiv ((IsLocalization.algEquiv p.asIdeal.primeCompl
    ((Sp A).Os x) (Localization.AtPrime p.asIdeal)).restrictScalars K)

section Scheme

variable {X XF : Scheme.{w}} {K F : Type w}

section Flat

variable [CommRing K] [CommRing F] {u : XF ⟶ X} {πF : XF ⟶ Sp F} {π : X ⟶ Sp K}
  [LocallyOfFinitePresentation π] {i : K →+* F}

set_option backward.isDefEq.respectTransparency false in
private theorem smoothAt_descend_chart (sq : IsPullback u πF π (Sp.map i)) (hi : i.Flat)
    {y : XF} (hy : πF.SmoothAt y) {A : Type w} [CommRing A]
    (j : Sp A ⟶ X) [IsOpenImmersion j] (hj : u y ∈ Set.range j) : π.SmoothAt (u y) := by
  let := i.toAlgebra
  let := (Sp.pre (j ≫ π)).toAlgebra
  have hπ : Sp.map (algebraMap K A) = j ≫ π := Sp.map_pre _
  have : Module.Flat K F := RingHom.flat_algebraMap_iff.mp hi
  have : Algebra.FiniteType K A := by
    have hf : LocallyOfFiniteType (Sp.map (algebraMap K A)) := hπ.symm ▸ inferInstanceAs
      (LocallyOfFiniteType (j ≫ π))
    exact RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hf)
  let a := Sp.map (Algebra.TensorProduct.includeRight : A →ₐ[K] F ⊗[K] A).toRingHom
  let b := Sp.map (algebraMap F (F ⊗[K] A))
  have rect : IsPullback a b (j ≫ π) (Sp.map i) := by
    rw [← hπ]
    exact (Sp.pb_tensor K F A).flip
  let jF := sq.lift (a ≫ j) b (by rw [Category.assoc, rect.w])
  have top : IsPullback a jF j u := rect.of_bot' sq
  have : IsOpenImmersion jF := MorphismProperty.of_isPullback (P := @IsOpenImmersion) top
    (inferInstance : IsOpenImmersion j)
  obtain ⟨x, hx⟩ := hj
  obtain ⟨z, hz, hyz⟩ := Scheme.Pullback.exists_preimage_pullback x y hx
  let q := top.isoPullback.inv z
  have ha : a q = x := by
    rw [← hz, ← top.isoPullback_inv_fst, Scheme.Hom.comp_apply]
  have hjF : jF q = y := by
    rw [← hyz, ← top.isoPullback_inv_snd, Scheme.Hom.comp_apply]
  have hb : b.SmoothAt q := by
    have he : jF ≫ πF = b := sq.lift_snd ..
    rw [← he]
    exact (jF.smoothAt q).comp (hjF.symm ▸ hy)
  have hq := (smoothAt_sp_iff q hb.fpAt).mp hb
  have hp : (j ≫ π).SmoothAt (a q) := by
    have hfp := (j ≫ π).fpAt (a q)
    rw [← hπ] at hfp ⊢
    exact (smoothAt_sp_iff (a q) hfp).mpr (smooth_comap_tensor K F A q hq)
  rw [← hx, ← ha]
  exact hp.of_open

/-- Smoothness is reflected at each point above a flat change of affine base. -/
theorem smoothAt_flat_pullback_iff (sq : IsPullback u πF π (Sp.map i)) (hi : i.Flat)
    (y : XF) : πF.SmoothAt y ↔ π.SmoothAt (u y) := by
  refine ⟨fun hy ↦ ?_, Scheme.Hom.SmoothAt.baseChange sq⟩
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show u y ∈ (⊤ : X.Opens) from trivial)
  exact smoothAt_descend_chart sq hi hy (A := Γ(X, U)) hU.fromSpec
    (by rw [hU.range_fromSpec]; exact hyU)

/-- Exact equality of open subschemes, without a presentation assumption on the chosen pullback. -/
theorem smoothLocus_flat_pullback (sq : IsPullback u πF π (Sp.map i)) (hi : i.Flat) :
    letI : LocallyOfFinitePresentation πF := MorphismProperty.of_isPullback
      (P := @LocallyOfFinitePresentation) sq inferInstance
    u ⁻¹ᵁ π.smoothLocus = πF.smoothLocus := by
  have : LocallyOfFinitePresentation πF := MorphismProperty.of_isPullback
    (P := @LocallyOfFinitePresentation) sq inferInstance
  ext y
  change u y ∈ π.smoothLocus ↔ y ∈ πF.smoothLocus
  rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.mem_smoothLocus]
  exact ⟨fun h ↦ ((smoothAt_flat_pullback_iff sq hi y).mpr ⟨π.fpAt _, h⟩).formal,
    fun h ↦ ((smoothAt_flat_pullback_iff sq hi y).mp ⟨πF.fpAt _, h⟩).formal⟩

end Flat

variable [Field K] [Field F] {u : XF ⟶ X} {πF : XF ⟶ Sp F} {π : X ⟶ Sp K}
  [LocallyOfFiniteType π] {i : K →+* F}

/-- Pointwise descent and ascent for any field extension, including inseparable ones. -/
theorem smoothAt_field_pullback_iff (sq : IsPullback u πF π (Sp.map i)) (y : XF) :
    πF.SmoothAt y ↔ π.SmoothAt (u y) := by
  let := i.toAlgebra
  exact smoothAt_flat_pullback_iff sq (RingHom.flat_algebraMap_iff.mpr inferInstance) y

/-- The smooth locus of a locally finite type scheme commutes with arbitrary field extension. -/
theorem smoothLocus_field_pullback (sq : IsPullback u πF π (Sp.map i)) :
    letI : LocallyOfFiniteType πF := MorphismProperty.of_isPullback
      (P := @LocallyOfFiniteType) sq inferInstance
    u ⁻¹ᵁ π.smoothLocus = πF.smoothLocus := by
  let := i.toAlgebra
  exact smoothLocus_flat_pullback sq (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- Both smooth open immersions, as a cartesian square on the actual chosen schemes. -/
theorem smoothLocus_field_square (sq : IsPullback u πF π (Sp.map i)) :
    letI : LocallyOfFiniteType πF := MorphismProperty.of_isPullback
      (P := @LocallyOfFiniteType) sq inferInstance
    ∃ v : πF.smoothLocus.toScheme ⟶ π.smoothLocus.toScheme,
      IsPullback v πF.smoothLocus.ι π.smoothLocus.ι u := by
  have : LocallyOfFiniteType πF := MorphismProperty.of_isPullback
    (P := @LocallyOfFiniteType) sq inferInstance
  rw [← smoothLocus_field_pullback sq]
  exact ⟨_, isPullback_morphismRestrict u π.smoothLocus⟩

end Scheme

#print axioms smoothAt_flat_pullback_iff
#print axioms smoothLocus_flat_pullback
#print axioms smoothAt_field_pullback_iff
#print axioms smoothLocus_field_pullback
#print axioms smoothLocus_field_square

section Normalization

variable {U V X Y : Scheme.{w}}

/-- Transport relative normalization across an isomorphism of sources over the same base. -/
private noncomputable def normalizationSourceIso {f : U ⟶ X} {g : V ⟶ X}
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
    (e : U ≅ V) (h : e.hom ≫ g = f) : f.normalization ≅ g.normalization where
  hom := f.normalizationDesc (e.hom ≫ g.toNormalization) g.fromNormalization (by simp [h])
  inv := g.normalizationDesc (e.inv ≫ f.toNormalization) f.fromNormalization
    (by simp [← h])
  hom_inv_id := by
    apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization <;> simp
  inv_hom_id := by
    apply Scheme.Hom.normalization.hom_ext g _ _ g.fromNormalization <;> simp

variable {v : V ⟶ U} {j' : V ⟶ Y} {j : U ⟶ X} {u : Y ⟶ X}
  [QuasiCompact j] [QuasiSeparated j] [QuasiCompact j'] [QuasiSeparated j']

/-- Compare relative normalization for a chosen pullback, not just `pullback.snd`. -/
noncomputable def normalizationComparison (sq : IsPullback v j' j u) :
    j'.normalization ⟶ pullback j.fromNormalization u :=
  (normalizationSourceIso sq.isoPullback sq.isoPullback_hom_snd).hom ≫ j.normalizationPullback u

/-- The comparison is integral for an arbitrary change of base. -/
theorem normalizationComparison_integral (sq : IsPullback v j' j u) :
    IsIntegralHom (normalizationComparison sq) := by
  unfold normalizationComparison
  infer_instance

/-- The comparison respects both the map to the base and the map from the given source. -/
theorem normalizationComparison_maps (sq : IsPullback v j' j u) :
    normalizationComparison sq ≫ pullback.snd _ _ = j'.fromNormalization ∧
    j'.toNormalization ≫ normalizationComparison sq ≫ pullback.fst _ _ =
      v ≫ j.toNormalization := by
  simp [normalizationComparison, normalizationSourceIso]

/-- Invertibility for smooth change of base, transported from the canonical pullback. -/
theorem normalizationComparison_isIso (sq : IsPullback v j' j u) [Smooth u] :
    IsIso (normalizationComparison sq) := by
  unfold normalizationComparison
  infer_instance

/-- Smooth change of base makes the relative normalization square cartesian. -/
theorem normalization_isPullback (sq : IsPullback v j' j u) [Smooth u] :
    IsPullback (normalizationComparison sq ≫ pullback.fst _ _) j'.fromNormalization
      j.fromNormalization u := by
  have := normalizationComparison_isIso sq
  have h := (normalizationComparison_maps sq).1
  exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition,
    ← Category.assoc, h]⟩ (asIso (normalizationComparison sq)) rfl h

end Normalization

section Certificate

variable {K F : Type w} [Field K] [Field F] {X XF : Scheme.{w}}
  {u : XF ⟶ X} {πF : XF ⟶ Sp F} {π : X ⟶ Sp K} {i : K →+* F}

/-- For a number-field extension, compare the normalizations of named opens directly.
This avoids dependent rewriting of quasi-compactness witnesses in a modification. -/
theorem normalization_open_numberField [CharZero K] [NumberField F]
    (sq : IsPullback u πF π (Sp.map i)) {O : X.Opens} {OF : XF.Opens}
    [QuasiCompact O.ι] [QuasiCompact OF.ι] (he : u ⁻¹ᵁ O = OF) :
    ∃ t : OF.ι.normalization ⟶ O.ι.normalization,
      IsPullback t OF.ι.fromNormalization O.ι.fromNormalization u ∧
      IsPullback t (OF.ι.fromNormalization ≫ πF) (O.ι.fromNormalization ≫ π) (Sp.map i) := by
  have hi : i.Finite := RingHom.Finite.of_comp_finite (f := algebraMap ℚ K) (by
    rw [RingHom.ext_rat (i.comp (algebraMap ℚ K)) (algebraMap ℚ F)]
    exact RingHom.finite_algebraMap.mpr inferInstance)
  have : Smooth (Sp.map i) := by
    rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
    change i.Smooth
    let := i.toAlgebra
    have : Algebra.FiniteType K F := RingHom.finiteType_algebraMap.mp hi.to_finiteType
    exact RingHom.smooth_algebraMap.mpr ⟨.of_perfectField,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have : Smooth u := MorphismProperty.of_isPullback (P := @Smooth) sq.flip inferInstance
  subst OF
  have ht := normalization_isPullback (isPullback_morphismRestrict u O)
  exact ⟨_, ht, ht.paste_vert sq⟩

variable [LocallyOfFiniteType π]

/-- Compare the normalizations relative to the two smooth opens. The first square controls
projection to the original node; the second is the square over the fields used for descent. -/
theorem smoothLocus_normalization_pullback (sq : IsPullback u πF π (Sp.map i))
    [Smooth (Sp.map i)] :
    letI : LocallyOfFiniteType πF := MorphismProperty.of_isPullback
      (P := @LocallyOfFiniteType) sq inferInstance
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian πF
    ∃ t : πF.smoothLocus.ι.normalization ⟶ π.smoothLocus.ι.normalization,
      IsPullback t πF.smoothLocus.ι.fromNormalization π.smoothLocus.ι.fromNormalization u ∧
      IsPullback t (πF.smoothLocus.ι.fromNormalization ≫ πF)
        (π.smoothLocus.ι.fromNormalization ≫ π) (Sp.map i) := by
  have : LocallyOfFiniteType πF := MorphismProperty.of_isPullback
    (P := @LocallyOfFiniteType) sq inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian πF
  have : Smooth u := MorphismProperty.of_isPullback (P := @Smooth) sq.flip inferInstance
  obtain ⟨v, hv⟩ := smoothLocus_field_square sq
  have ht := normalization_isPullback hv
  exact ⟨_, ht, ht.paste_vert sq⟩

/-- In the number-field case smoothness of the extension is a conclusion, not an input. -/
theorem smoothLocus_normalization_numberField [CharZero K] [NumberField F]
    (sq : IsPullback u πF π (Sp.map i)) :
    letI : LocallyOfFiniteType πF := MorphismProperty.of_isPullback
      (P := @LocallyOfFiniteType) sq inferInstance
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian πF
    ∃ t : πF.smoothLocus.ι.normalization ⟶ π.smoothLocus.ι.normalization,
      IsPullback t πF.smoothLocus.ι.fromNormalization π.smoothLocus.ι.fromNormalization u ∧
      IsPullback t (πF.smoothLocus.ι.fromNormalization ≫ πF)
        (π.smoothLocus.ι.fromNormalization ≫ π) (Sp.map i) := by
  have : LocallyOfFiniteType πF := MorphismProperty.of_isPullback
    (P := @LocallyOfFiniteType) sq inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian πF
  exact normalization_open_numberField sq (smoothLocus_field_pullback sq)

end Certificate

#print axioms normalizationComparison
#print axioms normalizationComparison_integral
#print axioms normalizationComparison_maps
#print axioms normalizationComparison_isIso
#print axioms normalization_isPullback
#print axioms normalization_open_numberField
#print axioms smoothLocus_normalization_pullback
#print axioms smoothLocus_normalization_numberField

end Positive.Whole
