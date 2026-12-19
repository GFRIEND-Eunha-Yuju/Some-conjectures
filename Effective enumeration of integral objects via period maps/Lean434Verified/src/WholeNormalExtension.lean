/-
The affine comparison below adapts the proof of smooth base change in
Mathlib.AlgebraicGeometry.Normalization (Copyright (c) 2025 Andrew Yang,
Apache 2.0 license).
-/
import WholeSmoothDescent
import WholeNormalFinite
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-! # Relative normalization under extension of a perfect field

A field extension need not be finitely presented. We put the finitely many coefficients
of an integral element and of a monic equation into one smooth algebra. A linear
retraction, not a ring retraction, suffices to reflect the equation after tensoring.

We then deduce preservation of stalkwise normality for locally finite type schemes
by comparing the relative normalizations of their smooth loci on integral affine opens.
-/

open AlgebraicGeometry CategoryTheory Limits TensorProduct Polynomial

namespace Positive.Whole

universe w

section Approximation

variable {K F R S : Type w} [Field K] [Field F] [Algebra K F] [PerfectField K]
  [CommRing R] [CommRing S] [Algebra K R] [Algebra R S]

/-- A finite part of an arbitrary field extension lies in an embedded smooth algebra. -/
private theorem smoothPiece (K : Type w) [Field K] [PerfectField K] [Algebra K F]
    (t : Finset F) :
    ∃ (E : Type w) (_ : CommRing E) (_ : Algebra K E) (_ : Algebra.Smooth K E)
      (φ : E →ₐ[K] F), Function.Injective φ ∧ ∀ z ∈ t, z ∈ Set.range φ := by
  let A := Algebra.adjoin K (t : Set F)
  have : Algebra.FiniteType K A := A.fg_iff_finiteType.mp ⟨t, rfl⟩
  have : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.IsSmoothAt K (⊥ : Ideal A) := by
    unfold Algebra.IsSmoothAt Localization.AtPrime
    rw [Ideal.primeCompl_bot]
    change Algebra.FormallySmooth K (FractionRing A)
    exact .of_perfectField
  obtain ⟨a, ha, hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth K (⊥ : Ideal A)
  have h : ∀ y : Submonoid.powers a, IsUnit (A.val y.val) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr (show A.val a ≠ 0 from fun h ↦ ha (show a = 0 from
      Subtype.ext h))).pow n
  let φ : Localization.Away a →ₐ[K] F := IsLocalization.liftAlgHom h
  have he (x : A) : φ (algebraMap A (Localization.Away a) x) = A.val x := by
    exact IsLocalization.lift_eq (g := A.val.toRingHom) h x
  refine ⟨_, _, _, hs, φ, ?_, fun z hz ↦ ?_⟩
  · refine (IsLocalization.lift_injective_iff (S := Localization.Away a)
      (g := A.val.toRingHom) h).mpr fun x y ↦ ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · exact (he x).symm.trans ((congrArg φ e).trans (he y))
    · exact congrArg _ (Subtype.ext e : x = y)
  · let x : A := ⟨z, Algebra.subset_adjoin hz⟩
    exact ⟨_, he x⟩

/-- Smooth pieces of a scalar extension can be chosen to split as modules over the
original ring. In particular they stay embedded even after a nonflat tensor product. -/
private theorem smoothPiece_baseChange (e : R ⊗[K] F ≃ₐ[R] S) (t : Finset S) :
    ∃ (D : Type w) (_ : CommRing D) (_ : Algebra R D) (_ : Algebra.Smooth R D)
      (φ : D →ₐ[R] S) (l : S →ₗ[R] D), Function.LeftInverse l φ ∧
      ∀ z ∈ t, z ∈ Set.range φ := by
  classical
  choose s hs using fun z : S ↦ TensorProduct.exists_finset (e.symm z)
  obtain ⟨E, _, _, hE, j, hj, hjt⟩ := smoothPiece K (t.biUnion fun z ↦ (s z).image Prod.snd)
  obtain ⟨p, hp⟩ := j.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hj)
  have hp' (x : E) : p (j x) = x := LinearMap.congr_fun hp x
  let φ := e.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id R R) j)
  let l := (AlgebraTensorModule.map (LinearMap.id (R := R) (M := R)) p).comp
    e.symm.toLinearMap
  refine ⟨_, _, _, Algebra.Smooth.baseChange K E R, φ, l, ?_, ?_⟩
  · intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r x => simp [φ, l, hp']
  · intro z hz
    rw [← e.apply_symm_apply z, hs, map_sum]
    change (∑ x ∈ s z, e (x.1 ⊗ₜ[K] x.2)) ∈ φ.range
    apply sum_mem
    intro b hb
    obtain ⟨a, ha⟩ := hjt b.2 (Finset.mem_biUnion.mpr
      ⟨z, hz, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩)
    exact ⟨b.1 ⊗ₜ[K] a, by simp [φ, ha]⟩

end Approximation

section IntegralClosure

variable {K F R S B D : Type w} [Field K] [Field F] [Algebra K F] [PerfectField K]
  [CommRing R] [CommRing S] [CommRing B] [CommRing D] [Algebra K R] [Algebra R S]
  [Algebra R B] [Algebra R D]

private theorem descendIntegral (φ : D →ₐ[R] S) (l : S →ₗ[R] D)
    (hl : Function.LeftInverse l φ) (x : D ⊗[R] B) (p : S[X]) (hp : p.Monic)
    (hc : ∀ n ∈ p.support, p.coeff n ∈ Set.range φ)
    (hz : p.eval₂ (algebraMap S (S ⊗[R] B))
      (Algebra.TensorProduct.map φ (AlgHom.id R B) x) = 0) : IsIntegral D x := by
  let f := Algebra.TensorProduct.map φ (AlgHom.id R B)
  have hf : Function.LeftInverse (TensorProduct.map l (LinearMap.id (R := R) (M := B))) f := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add, hy, hz]
    | tmul a b => simp [f, hl a]
  have he : f.toRingHom.comp (algebraMap D (D ⊗[R] B)) =
      (algebraMap S (S ⊗[R] B)).comp φ.toRingHom := by
    ext a
    simp [f, Algebra.TensorProduct.algebraMap_apply]
  have hq : p ∈ Polynomial.lifts φ.toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ∈ p.support
    · exact hc n hn
    · exact ⟨0, by rw [map_zero, Polynomial.notMem_support_iff.mp hn]⟩
  obtain ⟨q, hq⟩ := hq
  change q.map φ.toRingHom = p at hq
  refine ⟨q, Polynomial.monic_of_injective (f := φ.toRingHom) hl.injective (hq.symm ▸ hp), ?_⟩
  apply hf.injective
  change f.toRingHom _ = f.toRingHom 0
  rw [map_zero, Polynomial.hom_eval₂, he, ← Polynomial.eval₂_map, hq]
  exact hz

/-- Integral closure commutes with *arbitrary* scalar extension from a perfect field,
including extension to the complex numbers. Neither `R` nor `B` need be domains. -/
theorem toIntegralClosure_fieldExtension (e : R ⊗[K] F ≃ₐ[R] S) (B : Type w)
    [CommRing B] [Algebra R B] :
    Function.Bijective (TensorProduct.toIntegralClosure R S B) := by
  classical
  have : Module.Flat R S := Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  refine ⟨TensorProduct.toIntegralClosure_injective_of_flat, ?_⟩
  rintro ⟨x, p, hp, hz⟩
  obtain ⟨t, ht⟩ := TensorProduct.exists_finset x
  obtain ⟨D, _, _, hs, φ, l, hl, hm⟩ := smoothPiece_baseChange e
    (t.image Prod.fst ∪ p.support.image p.coeff)
  let f := Algebra.TensorProduct.map φ (AlgHom.id R B)
  have hx : x ∈ f.range := by
    rw [ht]
    apply sum_mem
    intro b hb
    obtain ⟨a, ha⟩ := hm b.1 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))
    exact ⟨a ⊗ₜ[R] b.2, by simp [f, ha]⟩
  obtain ⟨y, hy⟩ := hx
  change f y = x at hy
  have hi : IsIntegral D y := descendIntegral φ l hl y p hp (fun n hn ↦
    hm _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, hn, rfl⟩)))
    (by change p.eval₂ _ (f y) = 0; rw [hy]; exact hz)
  obtain ⟨z, he⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := R) (S := D) (B := B)).2 ⟨y, hi⟩
  refine ⟨Algebra.TensorProduct.map φ (AlgHom.id R (integralClosure R B)) z, Subtype.ext ?_⟩
  have he' : Algebra.TensorProduct.map (AlgHom.id D D) (integralClosure R B).val z = y :=
    congrArg Subtype.val he
  change Algebra.TensorProduct.map (AlgHom.id S S) (integralClosure R B).val _ = x
  rw [← hy, ← he']
  clear he he'
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [f]

end IntegralClosure

#print axioms toIntegralClosure_fieldExtension

section Sections

variable {K F : Type w} [Field K] [Field F] {S Y : Scheme.{w}}
  {g : Y ⟶ S} {πF : Y ⟶ Sp F} {π : S ⟶ Sp K} {i : K →+* F}

private theorem flat_fieldMap (i : K →+* F) : Flat (Sp.map i) := by
  rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Flat)]
  change i.Flat
  let := i.toAlgebra
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
private theorem fieldSections (sq : IsPullback g πF π (Sp.map i)) {U : S.Opens}
    (hU : IsAffineOpen U) :
    letI := (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom.toAlgebra
    ∃ (_ : Algebra K Γ(S, U)) (_ : Algebra K F),
      Nonempty (Γ(S, U) ⊗[K] F ≃ₐ[Γ(S, U)] Γ(Y, g ⁻¹ᵁ U)) := by
  have : Flat (Sp.map i) := flat_fieldMap i
  let k := Scheme.ΓSpecIso (CommRingCat.of K)
  let l := Scheme.ΓSpecIso (CommRingCat.of F)
  let a := π.appLE ⊤ U (by simp)
  let b := (Sp.map i).appLE ⊤ ⊤ (by simp)
  let h := pushoutSection sq (US := ⊤) (UT := ⊤) (UX := U) (UY := g ⁻¹ᵁ U)
    (by simp) (by simp) (by simp)
  have hi : IsIso h := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right sq
    (by simp) (by simp) (by simp) (isAffineOpen_top _) (isAffineOpen_top _)
    hU.isCompact hU.isQuasiSeparated
  let α := k.inv ≫ a
  let β := k.inv ≫ b ≫ l.hom
  let := α.hom.toAlgebra
  let := β.hom.toAlgebra
  let := (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  let d := pushout.map α β a b (𝟙 _) l.inv k.inv (by simp [α]) (by simp [β])
  have : IsIso d := by unfold d; infer_instance
  let e₀ := (CommRingCat.isPushout_tensorProduct K Γ(S, U) F).isoPushout ≪≫
    asIso d ≪≫ asIso h
  refine ⟨_, _, ⟨{ toRingEquiv := e₀.commRingCatIsoToRingEquiv, commutes' := ?_ }⟩⟩
  intro r
  change (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ e₀.hom) r =
    (g.appLE U (g ⁻¹ᵁ U) le_rfl) r
  congr 2
  simp [e₀, d, h, a, b, pushoutSection, pushout.inl_desc_assoc]

end Sections

section Comparison

variable {K F : Type w} [Field K] [Field F] [PerfectField K] {X S Y : Scheme.{w}}
  {g : Y ⟶ S} {πF : Y ⟶ Sp F} {π : S ⟶ Sp K} {i : K →+* F}

set_option maxHeartbeats 1600000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Relative normalization of any qcqs morphism commutes with an arbitrary extension
of the perfect ground field. Use whole inverse images of affine opens, not arbitrary
smaller affines, so that the section algebra is a scalar extension. -/
theorem normalizationPullback_fieldExtension (sq : IsPullback g πF π (Sp.map i))
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] : IsIso (f.normalizationPullback g) := by
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) sq.flip (flat_fieldMap i)
  have : IsAffineHom g := MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip inferInstance
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((pullback.snd _ g ≫ g) x)) isOpen_univ
  let V := g ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage g
  have hxV : pullback.snd f.fromNormalization g x ∈ V := hxU
  have hVU : V ≤ g ⁻¹ᵁ U := le_rfl
  let W := pullback.snd (Scheme.Hom.fromNormalization f) g ⁻¹ᵁ V
  refine ⟨W, hxV, (isIso_morphismRestrict_iff_isIso_app _ (U := W) (hV.preimage _)).mpr ?_⟩
  have := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right
    (.of_hasPullback f.fromNormalization g) hVU le_rfl (UY := W)
    (by simp_rw [W, ← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage,
      ← Scheme.Hom.preimage_inf, inf_eq_right.mpr hVU]) hU hV
    (hU.preimage f.fromNormalization).isCompact (hU.preimage f.fromNormalization).isQuasiSeparated
  rw [← @isIso_comp_left_iff _ _ _ _ _ _ _ this,
    ← isIso_comp_left_iff (pushout.congrHom f.fromNormalization.app_eq_appLE rfl).hom]
  obtain ⟨_, _, ⟨eU⟩⟩ := fieldSections sq hU
  algebraize [(f.app U).hom, (g.appLE U V hVU).hom, ((pullback.snd f g).app V).hom]
  have := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right
    (.of_hasPullback f g) hVU le_rfl (UY := pullback.snd f g ⁻¹ᵁ V)
    (by simp_rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage,
      ← Scheme.Hom.preimage_inf, inf_eq_right.mpr hVU]) hU hV (f.isCompact_preimage hU.isCompact)
    (f.isQuasiSeparated_preimage hU.isQuasiSeparated)
  let e₀ := (CommRingCat.isPushout_tensorProduct ..).flip.isoPushout ≪≫
    (pushout.congrHom f.app_eq_appLE rfl ≪≫ @asIso _ _ _ _ _ this :)
  let e : Γ(Y, V) ⊗[Γ(S, U)] Γ(X, f ⁻¹ᵁ U) ≃ₐ[Γ(Y, V)] Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V) :=
    { toRingEquiv := e₀.commRingCatIsoToRingEquiv,
      commutes' r := by
        change (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ e₀.hom) r =
          (pullback.snd f g).app V r
        congr 2
        simp [e₀, pushout.inr_desc_assoc, Scheme.Hom.app_eq_appLE] }
  let ψ : Γ(Y, V) ⊗[Γ(S, U)] integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(Y, V)]
      integralClosure Γ(Y, V) Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V) :=
    e.mapIntegralClosure.toAlgHom.comp (TensorProduct.toIntegralClosure _ _ _)
  have hψ : Function.Bijective ψ := e.mapIntegralClosure.bijective.comp
    (toIntegralClosure_fieldExtension eU _)
  let φ : pushout (f.fromNormalization.app U) (g.appLE U V hVU) ⟶
      Γ((pullback.snd f g).normalization, f.normalizationPullback g ⁻¹ᵁ W) :=
    pushout.map _ _ (CommRingCat.ofHom (algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U))))
      (g.appLE U V hVU) (f.normalizationObjIso hU).hom (𝟙 _) (𝟙 _)
      (by simp [Scheme.Hom.fromNormalization_app _ hU]) (by simp) ≫
    (CommRingCat.isPushout_tensorProduct ..).flip.isoPushout.inv ≫
    (RingEquiv.ofBijective ψ.toRingHom hψ).toCommRingCatIso.hom ≫
    ((pullback.snd f g).normalizationObjIso hV).inv ≫
    (pullback.snd f g).normalization.presheaf.map (eqToHom
      (by simp only [W, ← Scheme.Hom.comp_preimage, Scheme.Hom.normalizationPullback_snd])).op
  convert! show IsIso φ by dsimp only [φ]; infer_instance using 1
  ext1
  · dsimp [φ]
    simp only [Scheme.Hom.app_eq_appLE, colimit.ι_desc_assoc, span_left, PushoutCocone.mk_pt,
      PushoutCocone.mk_ι_app, Category.id_comp, Scheme.Hom.appLE_comp_appLE, eqToHom_op,
      Category.assoc, IsPushout.inl_isoPushout_inv_assoc]
    simp_rw [← Category.assoc, ← IsIso.comp_inv_eq]
    simp only [← Functor.map_inv, inv_eqToHom, Scheme.Hom.appLE_map, IsIso.Iso.inv_inv,
      Category.assoc]
    have : Mono (CommRingCat.ofHom (integralClosure Γ(Y, V)
        Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V)).val.toRingHom) :=
      ConcreteCategory.mono_of_injective _ Subtype.val_injective
    rw [← cancel_mono (CommRingCat.ofHom (Subalgebra.val _).toRingHom)]
    simp only [Category.assoc, Scheme.Hom.normalizationObjIso_hom_val, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.toNormalization_normalizationPullback_fst, ← CommRingCat.ofHom_comp]
    have H : pullback.snd f g ⁻¹ᵁ V ≤ pullback.fst f g ⁻¹ᵁ f ⁻¹ᵁ U := by
      rw [← Scheme.Hom.comp_preimage (pullback.fst f g) f, pullback.condition,
        Scheme.Hom.comp_preimage]
    trans (f.normalizationObjIso hU).hom ≫ CommRingCat.ofHom
        (integralClosure Γ(S, U) Γ(X, f ⁻¹ᵁ U)).val.toRingHom ≫ (pullback.fst f g).appLE _ _ H
    · rw [reassoc_of% Scheme.Hom.normalizationObjIso_hom_val, Scheme.Hom.appLE_comp_appLE]
    · congr 1
      ext x
      change (pullback.fst f g).appLE _ _ H x = _
      trans (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ e₀.hom) x
      · congr 2; simp [e₀, pushout.inl_desc_assoc]
      · simp [ψ, toIntegralClosure, e]; rfl
  · dsimp [φ]
    simp only [Scheme.Hom.app_eq_appLE, colimit.ι_desc_assoc, span_right, PushoutCocone.mk_pt,
      PushoutCocone.mk_ι_app, Category.id_comp, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.normalizationPullback_snd, eqToHom_op, IsPushout.inr_isoPushout_inv_assoc]
    simp_rw [← Category.assoc, ← IsIso.comp_inv_eq]
    simp only [← Functor.map_inv, inv_eqToHom, Scheme.Hom.appLE_map, ← Scheme.Hom.app_eq_appLE,
      Scheme.Hom.fromNormalization_app _ hV, IsIso.Iso.inv_inv, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    exact congr(CommRingCat.ofHom $(ψ.comp_algebraMap.symm))

#print axioms normalizationPullback_fieldExtension

end Comparison

section Chosen

variable {K F : Type w} [Field K] [Field F] [PerfectField K] {U V X XF : Scheme.{w}}
  {u : XF ⟶ X} {πF : XF ⟶ Sp F} {π : X ⟶ Sp K} {i : K →+* F}
  {v : V ⟶ U} {j' : V ⟶ XF} {j : U ⟶ X}
  [QuasiCompact j] [QuasiSeparated j] [QuasiCompact j'] [QuasiSeparated j']

/-- On chosen models the canonical comparison, with both of its structure maps, is invertible. -/
theorem normalizationComparison_fieldExtension (sq : IsPullback u πF π (Sp.map i))
    (h : IsPullback v j' j u) : IsIso (normalizationComparison h) := by
  have := normalizationPullback_fieldExtension sq j
  unfold normalizationComparison
  infer_instance

/-- The induced map is cartesian both over the original scheme and over the fields. -/
theorem normalization_fieldExtension (sq : IsPullback u πF π (Sp.map i))
    (h : IsPullback v j' j u) :
    let t := normalizationComparison h ≫ pullback.fst _ _
    IsPullback t j'.fromNormalization j.fromNormalization u ∧
    IsPullback t (j'.fromNormalization ≫ πF) (j.fromNormalization ≫ π) (Sp.map i) := by
  have := normalizationComparison_fieldExtension sq h
  have he := (normalizationComparison_maps h).1
  have ht : IsPullback (normalizationComparison h ≫ pullback.fst _ _) j'.fromNormalization
      j.fromNormalization u := IsPullback.of_iso_pullback
    ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, he]⟩
    (asIso (normalizationComparison h)) rfl he
  exact ⟨ht, ht.paste_vert sq⟩

/-- Named opens, allowing their use without replacing dependent data in a modification. -/
theorem normalization_open_fieldExtension (sq : IsPullback u πF π (Sp.map i))
    {O : X.Opens} {OF : XF.Opens} [QuasiCompact O.ι] [QuasiCompact OF.ι]
    (he : u ⁻¹ᵁ O = OF) :
    ∃ t : OF.ι.normalization ⟶ O.ι.normalization,
      IsPullback t OF.ι.fromNormalization O.ι.fromNormalization u ∧
      IsPullback t (OF.ι.fromNormalization ≫ πF) (O.ι.fromNormalization ≫ π) (Sp.map i) := by
  subst OF
  exact ⟨_, normalization_fieldExtension sq (isPullback_morphismRestrict u O)⟩

/-- The comparison needed for the two smooth-locus normalizations. In characteristic
zero one can in particular take `F = ℂ`, with no finite generation assumption on `F/K`. -/
theorem smoothLocus_normalization_fieldExtension [LocallyOfFiniteType π]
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
  exact normalization_open_fieldExtension sq (smoothLocus_field_pullback sq)

end Chosen

#print axioms normalizationComparison_fieldExtension
#print axioms normalization_fieldExtension
#print axioms normalization_open_fieldExtension
#print axioms smoothLocus_normalization_fieldExtension

section NormalStalks

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {X XF : Scheme.{0}}

private theorem normal_sections [AlgebraicGeometry.IsIntegral X] [IsAffine X]
    (hn : nnNormal X) : IsIntegrallyClosed Γ(X, ⊤) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  let q : PrimeSpectrum Γ(X, ⊤) := ⟨p, inferInstance⟩
  let hX := isAffineOpen_top X
  let x := hX.fromSpec q
  let : Algebra Γ(X, ⊤) (X.Os x) :=
    X.presheaf.algebra_section_stalk (⟨x, trivial⟩ : (⊤ : X.Opens))
  have : IsLocalization.AtPrime (X.Os x) p := hX.isLocalization_stalk' q trivial
  have : IsIntegrallyClosed (X.Os x) := (hn x).2
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv p.primeCompl (X.Os x) (Localization.AtPrime p)).toRingEquiv

/-- On a normal integral affine scheme, sections of the relative normalization
embed into the function field and are integral over the original sections. -/
private theorem iso_fromNormalization [AlgebraicGeometry.IsIntegral X] [IsAffine X]
    (hn : nnNormal X) (O : X.Opens) [Nonempty O] [QuasiCompact O.ι] :
    IsIso O.ι.fromNormalization := by
  have := normal_sections hn
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.ofNonempty, trivial⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X ⊤ (isAffineOpen_top X)
  let p := O.ι.fromNormalization
  have : IsAffine O.ι.normalization := isAffine_of_isAffineHom p
  let b := O.ι.toNormalization.appTop ≫ O.topIso.hom ≫ X.germToFunctionField O
  have hb : Function.Injective b.hom := (X.germToFunctionField_injective O).comp
    ((ConcreteCategory.bijective_of_isIso O.topIso.hom).1.comp
      (OAI.NumberTheory.Transcendence.IntegralLLP.toNormalization O.ι).appTop_injective)
  have he : p.appTop ≫ b = X.germToFunctionField ⊤ := by
    dsimp only [p, b]
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop, Scheme.Hom.toNormalization_fromNormalization,
      O.ι_appTop, O.topIso_hom, ← Category.assoc, ← Functor.map_comp]
    exact X.presheaf.germ_res _ _ _
  have he' : b.hom.comp p.appTop.hom = algebraMap Γ(X, ⊤) X.functionField :=
    congrArg CommRingCat.Hom.hom he
  apply (HasAffineProperty.iff_of_isAffine (P := MorphismProperty.isomorphisms _) (f := p)).mpr
  refine ⟨inferInstance, (ConcreteCategory.isIso_iff_bijective p.appTop).mpr ⟨?_, ?_⟩⟩
  · intro a c h
    apply IsFractionRing.injective Γ(X, ⊤) X.functionField
    rw [← he']
    exact congrArg b.hom h
  · intro z
    have hp : p.appTop.hom.IsIntegral := p.isIntegral_app ⊤ (isAffineOpen_top X)
    have h := (hp z).map b.hom
    rw [he'] at h
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    exact ⟨a, hb (by rw [← he'] at ha; exact ha)⟩

variable {K F : Type} [Field K] [Field F] [PerfectField K]
  {u : XF ⟶ X} {πF : XF ⟶ Sp F} {π : X ⟶ Sp K} {i : K →+* F}

private theorem normal_affine_fieldExtension [AlgebraicGeometry.IsIntegral X] [IsAffine X]
    [LocallyOfFiniteType π] (sq : IsPullback u πF π (Sp.map i)) (hn : nnNormal X) :
    nnNormal XF := by
  have : LocallyOfFiniteType πF := MorphismProperty.of_isPullback
    (P := @LocallyOfFiniteType) sq inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian πF
  have : Nonempty π.smoothLocus := π.dense_smoothLocus_of_perfectField.nonempty.to_subtype
  obtain ⟨t, ht, -⟩ := smoothLocus_normalization_fieldExtension sq
  have : IsIso πF.smoothLocus.ι.fromNormalization :=
    ht.isIso_snd_of_isIso (iso_fromNormalization hn π.smoothLocus)
  have : Smooth (πF.smoothLocus.ι ≫ πF) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  exact nn_iso πF.smoothLocus.ι.fromNormalization (nn_normalization πF πF.smoothLocus.ι)

/-- Stalkwise normality of a locally finite type scheme over a perfect field is
preserved by arbitrary field extension. The scheme need not be irreducible, and
we do not assume that any component remains irreducible after base change. -/
theorem nnNormal_fieldExtension [LocallyOfFiniteType π]
    (sq : IsPullback u πF π (Sp.map i)) (hn : nnNormal X) : nnNormal XF := by
  intro y
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have hc := Scheme.isClopen_component (X := X) (fun x ↦ (hn x).1)
    (irreducibleComponent_mem_irreducibleComponents (u y))
  let C : X.Opens := ⟨irreducibleComponent (u y), hc.2⟩
  obtain ⟨U, hU, hy, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := C) (x := u y) mem_irreducibleComponent
  have hIr : IsIrreducible (U : Set X) :=
    ⟨⟨u y, hy⟩, isIrreducible_irreducibleComponent.2.open_subset U.2 hsub⟩
  have : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp hIr
  have : IsAffine U.toScheme := hU
  have hnU : nnNormal U.toScheme := by
    intro x
    have hb : Function.Bijective (U.ι.mapOs x) := ConcreteCategory.bijective_of_isIso (U.ι.stalkMap x)
    let e := RingEquiv.ofBijective (U.ι.mapOs x) hb
    have : IsDomain (X.Os (U.ι x)) := (hn _).1
    have : IsIntegrallyClosed (X.Os (U.ι x)) := (hn _).2
    exact ⟨e.symm.injective.isDomain e.symm, IsIntegrallyClosed.of_equiv e⟩
  have : AlgebraicGeometry.IsIntegral U.toScheme :=
    Scheme.isIntegral_of_domain (fun x ↦ (hnU x).1)
  exact nn_open (u ⁻¹ᵁ U).ι
    (normal_affine_fieldExtension ((isPullback_morphismRestrict u U).paste_vert sq) hnU) ⟨y, hy⟩

end NormalStalks

#print axioms nnNormal_fieldExtension

end Positive.Whole
