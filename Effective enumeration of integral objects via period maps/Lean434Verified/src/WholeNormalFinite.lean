import PositiveNFFinite
import PositiveNNNormal

/-! # Relative normalization of a smooth open over a number field

The finite-module argument of `PositiveNFFinite` works in characteristic zero.
The stalk argument of `PositiveNNNormal` only needs a field. Neither requires
that the smooth open be dense in the target.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors

namespace Positive.Whole

set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F]

section Finiteness

/-- An integral algebra embedded in a finite product of essentially finite type
fields is finite over the finite type base algebra. -/
private theorem finite_of_field_family [CharZero F] {A B : Type} [CommRing A] [CommRing B]
    {u : F →+* A} {f : A →+* B} (hu : u.FiniteType) (hf : f.IsIntegral)
    {ι : Type} [Finite ι] {K : ι → Type} [∀ i, Field (K i)]
    (g : ∀ i, B →+* K i)
    (hinj : Function.Injective fun b => fun i => g i b)
    (he : ∀ i, ((g i).comp (f.comp u)).EssFiniteType) : f.Finite := by
  let _ := u.toAlgebra
  let _ := f.toAlgebra
  have : Algebra.FiniteType F A := hu
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing F A
  let : ∀ i, Algebra A (g i).range := fun i => ((g i).rangeRestrict.comp f).toAlgebra
  have : ∀ i, Module.Finite A (g i).range := by
    intro i
    change ((g i).rangeRestrict.comp f).Finite
    exact RingHom.IsIntegral.finite_of_into_field
      (RingHom.IsIntegral.trans _ _ hf
        (RingHom.isIntegral_of_surjective _ (g i).rangeRestrict_surjective))
      hu (g := (g i).range.subtype) Subtype.val_injective (he i)
  let embedding : B →ₗ[A] (∀ i, (g i).range) :=
    { toFun := fun b i => (g i).rangeRestrict b
      map_add' := fun x y => funext fun i => map_add (g i).rangeRestrict x y
      map_smul' := by
        intro a b
        funext i
        change (g i).rangeRestrict (f a * b) =
          (g i).rangeRestrict (f a) * (g i).rangeRestrict b
        exact map_mul _ _ _ }
  change Module.Finite A B
  exact Module.Finite.of_injective embedding fun _ _ h =>
    hinj (funext fun i => congrArg Subtype.val (congrFun h i))

private theorem smooth_affine_cover {X : Scheme.{0}} (π : X ⟶ Sp F) [Smooth π] [CompactSpace X] :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → X.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ (∀ i, IsIntegral (U i).toScheme) ∧
      ∀ x : X, ∃ i, x ∈ U i := by
  classical
  have local_cover (x : X) :
      ∃ U : X.Opens, IsAffineOpen U ∧ IsIntegral U.toScheme ∧ x ∈ U := by
    let C : X.Opens := ⟨irreducibleComponent x,
      (π.isClopen_component_of_smooth (irreducibleComponent_mem_irreducibleComponents x)).2⟩
    obtain ⟨U, hU, hx, hsub⟩ := exists_isAffineOpen_mem_and_subset
      (U := C) (x := x) mem_irreducibleComponent
    have hIr : IsIrreducible (U : Set X) := by
      refine ⟨⟨x, hx⟩, ?_⟩
      intro s t hs ht h₁ h₂
      obtain ⟨a, ha, has⟩ := h₁
      obtain ⟨b, hb, hbt⟩ := h₂
      have hc : IsIrreducible (C : Set X) := isIrreducible_irreducibleComponent
      obtain ⟨z, _, ⟨hz, hzs⟩, _, hzt⟩ := hc.2 _ _ (U.2.inter hs) (U.2.inter ht)
        ⟨a, hsub ha, ha, has⟩ ⟨b, hsub hb, hb, hbt⟩
      exact ⟨z, hz, hzs, hzt⟩
    let : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp hIr
    exact ⟨U, hU, (U.ι ≫ π).isIntegral_of_smooth, hx⟩
  choose U ha hi hx using local_cover
  obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover (fun x : X => (U x : Set X))
    (fun x _ => (U x).2.mem_nhds (hx x))
  refine ⟨↥s, inferInstance, fun i => U i.val, fun i => ha i.val, fun i => hi i.val, ?_⟩
  intro x
  obtain ⟨i, hix⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨his, h⟩ := Set.mem_iUnion.mp hix
  exact ⟨⟨i, his⟩, h⟩

private theorem fields_of_cover {X : Scheme.{0}} (π : X ⟶ Sp F)
    [LocallyOfFiniteType π] {ι : Type} (U : ι → X.Opens)
    (ha : ∀ i, IsAffineOpen (U i)) (hi : ∀ i, IsIntegral (U i).toScheme)
    (hc : ∀ x : X, ∃ i, x ∈ U i) :
    ∃ (K : ι → Type) (_ : ∀ i, Field (K i)) (g : ∀ i, Γ(X, ⊤) →+* K i),
      Function.Injective (fun b => fun i => g i b) ∧
      ∀ i, ((g i).comp ((Scheme.ΓSpecIso (.of F)).inv ≫ π.appTop).hom).EssFiniteType := by
  let : ∀ i, IsDomain Γ(X, U i) := fun i => by
    let _ := hi i
    exact MulEquiv.isDomain Γ((U i).toScheme, ⊤)
      (U i).topIso.symm.commRingCatIsoToRingEquiv.toMulEquiv
  refine ⟨fun i => FractionRing Γ(X, U i), fun i => inferInstance,
    fun i => (algebraMap Γ(X, U i) (FractionRing Γ(X, U i))).comp
      (X.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op).hom, ?_, ?_⟩
  · intro a b h
    refine X.sheaf.eq_of_locally_eq' U ⊤ (fun _ => homOfLE le_top)
      (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (hc x)) a b ?_
    intro i
    exact IsFractionRing.injective Γ(X, U i) (FractionRing Γ(X, U i)) (congrFun h i)
  · intro i
    have hbase := RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of F)).inv.hom
      ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of F)).inv).mp
        inferInstance).surjective
    have hlocal := π.finiteType_appLE (isAffineOpen_top _) (ha i) le_top
    have hfrac : (algebraMap Γ(X, U i) (FractionRing Γ(X, U i))).EssFiniteType :=
      RingHom.essFiniteType_algebraMap.mpr
        (Algebra.EssFiniteType.of_isLocalization _ (Γ(X, U i))⁰)
    have hcomp := RingHom.EssFiniteType.comp (hlocal.comp hbase).essFiniteType hfrac
    exact hcomp

private theorem nf_via_global [CharZero F] {A B : Type} [CommRing A] [CommRing B]
    {u : F →+* A} {f : A →+* B} (hu : u.FiniteType) (hf : f.IsIntegral)
    {X : Scheme.{0}} (π : X ⟶ Sp F) [Smooth π] [CompactSpace X]
    (b : B →+* Γ(X, ⊤)) (hb : Function.Injective b)
    (he : b.comp (f.comp u) = ((Scheme.ΓSpecIso (.of F)).inv ≫ π.appTop).hom) :
    f.Finite := by
  obtain ⟨ι, hι, U, ha, hi, hc⟩ := smooth_affine_cover π
  obtain ⟨K, hK, g, hg, hft⟩ := fields_of_cover π U ha hi hc
  refine finite_of_field_family hu hf (fun i => (g i).comp b) (hg.comp hb) ?_
  intro i
  rw [RingHom.comp_assoc, he]
  exact hft i

variable {U W : Scheme.{0}} (j : U ⟶ W) (π : W ⟶ Sp F)

private theorem nf_app_comp (A : W.Opens) :
    π.appLE ⊤ A le_top ≫ j.app A ≫ (j ⁻¹ᵁ A).topIso.inv =
      ((j ⁻¹ᵁ A).ι ≫ j ≫ π).appTop := by
  rw [Scheme.Opens.topIso_inv_eq_appLE, j.app_eq_appLE, ← Category.assoc,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact ((j ⁻¹ᵁ A).ι ≫ j ≫ π).appLE_eq_app

variable [QuasiCompact j] [QuasiSeparated j]

private theorem nf_app_finite [CharZero F] [LocallyOfFiniteType π] [Smooth (j ≫ π)]
    (A : W.Opens) (hA : IsAffineOpen A) : (j.fromNormalization.app A).hom.Finite := by
  have : CompactSpace (j ⁻¹ᵁ A).toScheme :=
    isCompact_iff_compactSpace.mp (j.isCompact_preimage hA.isCompact)
  let _ := (j.app A).hom.toAlgebra
  let b := (j.normalizationObjIso hA).hom ≫
    CommRingCat.ofHom (integralClosure Γ(W, A) Γ(U, j ⁻¹ᵁ A)).val.toRingHom ≫
    (j ⁻¹ᵁ A).topIso.inv
  have hb : Function.Injective b.hom :=
    (ConcreteCategory.bijective_of_isIso (j ⁻¹ᵁ A).topIso.inv).1.comp
      (Subtype.val_injective.comp
        (ConcreteCategory.bijective_of_isIso (j.normalizationObjIso hA).hom).1)
  have hu : (Scheme.ΓSpecIso (.of F)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of F)).inv).2
  refine nf_via_global ((π.finiteType_appLE (isAffineOpen_top _) hA le_top).comp hu)
    (IsIntegralHom.isIntegral_app _ A hA) ((j ⁻¹ᵁ A).ι ≫ j ≫ π) b.hom hb ?_
  change ((Scheme.ΓSpecIso (.of F)).inv ≫ π.appLE ⊤ A le_top ≫
    j.fromNormalization.app A ≫ b).hom = _
  unfold b
  rw [j.fromNormalization_app hA, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← nf_app_comp j π A]
  rfl

/-- Finiteness of the relative normalization over a characteristic-zero field. -/
theorem nf_fromNormalization [CharZero F] [LocallyOfFiniteType π] [Smooth (j ≫ π)] :
    IsFinite j.fromNormalization where
  toIsAffineHom := (inferInstance : IsIntegralHom j.fromNormalization).toIsAffineHom
  finite_app A hA := nf_app_finite j π A hA

end Finiteness

section Normality

open OAI.NumberTheory.Transcendence.LineBundle OAI.NumberTheory.Vojta.Geometry

private theorem smooth_integrallyClosed_sections {U : Scheme.{0}} [IsIntegral U]
    (p : U ⟶ Sp F) [Smooth p] :
    IsIntegrallyClosed Γ(U, ⊤) := by
  let : Nonempty (⊤ : U.Opens) := ⟨⟨genericPoint U, trivial⟩⟩
  have : FaithfulSMul Γ(U, ⊤) U.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (U.germToFunctionField_injective ⊤)
  suffices IsIntegrallyClosedIn Γ(U, ⊤) U.functionField from
    IsIntegrallyClosed.of_isIntegrallyClosedIn Γ(U, ⊤) U.functionField
  refine isIntegrallyClosedIn_iff.mpr ⟨U.germToFunctionField_injective ⊤, ?_⟩
  intro f hf
  have hr : ∀ x : U, (1 : U.Line).Regular x (show U.Fn from f) := by
    intro x
    apply regular_one.mpr
    let y : (⊤ : U.Opens) := ⟨x, trivial⟩
    let : Algebra Γ(U, ⊤) (U.presheaf.stalk x) := U.presheaf.algebra_section_stalk y
    have : IsScalarTower Γ(U, ⊤) (U.presheaf.stalk x) U.functionField :=
      functionField_isScalarTower U ⊤ y
    have hn : IsIntegrallyClosed (U.presheaf.stalk x) := normal_of_smooth p x
    exact (isIntegrallyClosed_iff U.functionField).mp hn hf.tower_top
  obtain ⟨s, hs, he⟩ := regular_everywhere_iff.mp hr
  have h : U.RegOn (⊤ : U.Opens) s := fun x _ => U.regAt_𝒪.mp (hs x)
  refine ⟨h.sectionOf, ?_⟩
  change U.germOs ⊤ (genericPoint U) trivial h.sectionOf = f
  rw [h.germOs_sectionOf]
  exact he

open TopologicalSpace in
/-- Split the smooth source into integral pieces by induction on closed sets. -/
private theorem smooth_open_induction {W : Scheme.{0}} [IsAffine W]
    (π : W ⟶ Sp F) [LocallyOfFiniteType π]
    (P : ∀ U : Scheme.{0}, (U ⟶ W) → Prop)
    (h₀ : ∀ (U : Scheme.{0}) [IsEmpty U] (j : U ⟶ W) [IsOpenImmersion j], P U j)
    (h₁ : ∀ (U : Scheme.{0}) [IsIntegral U] (j : U ⟶ W) [IsOpenImmersion j]
      [Smooth (j ≫ π)], P U j)
    (h₂ : ∀ (U V D : Scheme.{0}) (j : U ⟶ W) [IsOpenImmersion j]
      (i : V ⟶ U) (k : D ⟶ U) [IsOpenImmersion i] [IsOpenImmersion k]
      [QuasiCompact i] [QuasiCompact k] (_e : IsColimit (BinaryCofan.mk i k)),
      P V (i ≫ j) → P D (k ≫ j) → P U j)
    (U : Scheme.{0}) (j : U ⟶ W) [IsOpenImmersion j] [Smooth (j ≫ π)] : P U j := by
  classical
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian π
  have : AlgebraicGeometry.IsNoetherian W := {}
  have : NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  suffices aux : ∀ S : Closeds U, ∀ (Y : Scheme.{0}) (l : Y ⟶ U) [IsClosedImmersion l],
      Set.range l = (S : Set U) → ∀ (a : Y ⟶ W) [IsOpenImmersion a] [Smooth (a ≫ π)],
      P Y a from aux ⊤ U (𝟙 U) (by simp) j
  intro S
  apply wellFounded_lt.induction S
  · intro S ih Y l hl he a ha hs
    cases isEmpty_or_nonempty Y with
    | inl h => exact h₀ Y a
    | inr h =>
      by_cases hc : ConnectedSpace Y
      · have : IsIntegral Y := (a ≫ π).isIntegral_of_smooth
        exact h₁ Y a
      have hn := mt (connectedSpace_iff_clopen.mpr ∘ And.intro h) hc
      push Not at hn
      obtain ⟨s, hs', hne, hfull⟩ := hn
      let V : Y.Opens := ⟨s, hs'.isOpen⟩
      let D : Y.Opens := ⟨sᶜ, hs'.isClosed.isOpen_compl⟩
      have hv : IsClosedImmersion V.ι := .of_isPreimmersion _ (V.range_ι.symm ▸ hs'.isClosed)
      have hd : IsClosedImmersion D.ι := .of_isPreimmersion _ (D.range_ι.symm ▸ hs'.compl.isClosed)
      have hc' : IsCompl V D := by
        constructor
        · apply disjoint_iff.mpr
          ext x
          change (x ∈ s ∧ x ∉ s) ↔ False
          simp
        · apply codisjoint_iff.mpr
          ext x
          change (x ∈ s ∨ x ∉ s) ↔ True
          exact iff_true_intro (Classical.em _)
      obtain ⟨e⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl V.ι D.ι (by simpa using hc')
      have step (B : Y.Opens) [IsClosedImmersion B.ι] (hb : (B : Set Y) ≠ Set.univ) :
          P B (B.ι ≫ a) := by
        let T : Closeds U := ⟨Set.range (B.ι ≫ l), (B.ι ≫ l).isClosedEmbedding.isClosed_range⟩
        have ht : T < S := by
          change Set.range (B.ι ≫ l) ⊂ (S : Set U)
          rw [← he]
          refine ⟨?_, fun hsub => hb (Set.eq_univ_of_forall fun x => ?_)⟩
          · rintro _ ⟨x, rfl⟩
            exact ⟨B.ι x, rfl⟩
          · obtain ⟨z, hz⟩ := hsub ⟨x, rfl⟩
            have hz' : B.ι z = x := l.isClosedEmbedding.injective hz
            rw [← hz']
            exact z.property
        have : Smooth ((B.ι ≫ a) ≫ π) := by rw [Category.assoc]; infer_instance
        exact ih T ht B (B.ι ≫ l) rfl (B.ι ≫ a)
      exact h₂ Y V D a V.ι D.ι e (step V hfull) (step D (by simpa [D] using hne.ne_empty))

private theorem normal_affine_target {U W : Scheme.{0}} [IsAffine W]
    (π : W ⟶ Sp F) [LocallyOfFiniteType π]
    (j : U ⟶ W) [IsOpenImmersion j] [QuasiCompact j] [Smooth (j ≫ π)] :
    nnNormal j.normalization := by
  let P : ∀ T : Scheme.{0}, (T ⟶ W) → Prop :=
    fun _ a => ∀ [QuasiCompact a] [QuasiSeparated a], nnNormal a.normalization
  have hn : P U j := by
    refine smooth_open_induction π P ?_ ?_ ?_ U j
    · intro T hempty a ha hq hs
      exact nn_empty a
    · intro T hint a ha hsm hq hs
      exact nn_affine a (smooth_integrallyClosed_sections (a ≫ π))
    · intro T V D a ha i k hi hk hqi hqk e hV hD hq hs
      exact nn_split a i k e (@hV inferInstance inferInstance) (@hD inferInstance inferInstance)
  exact @hn inferInstance inferInstance

/-- Every stalk of the relative normalization of a smooth open is a normal domain. -/
theorem nn_normalization {U W : Scheme.{0}}
    (π : W ⟶ Sp F) [LocallyOfFiniteType π]
    (j : U ⟶ W) [IsOpenImmersion j] [QuasiCompact j] [Smooth (j ≫ π)]
    (x : j.normalization) :
    IsDomain (j.normalization.Os x) ∧ IsIntegrallyClosed (j.normalization.Os x) := by
  suffices nnNormal j.normalization from this x
  apply nn_local j
  intro V hV
  have : IsAffine V := hV
  have : Smooth (pullback.snd j V.ι ≫ V.ι ≫ π) := by
    rw [← pullback.condition_assoc]
    infer_instance
  exact normal_affine_target (V.ι ≫ π) (pullback.snd j V.ι)

end Normality

/-- For an open in a scheme locally of finite type over a characteristic-zero field,
quasi-compactness of the immersion follows from local Noetherianity. -/
theorem normal_finite [CharZero F] {Z : Scheme.{0}} (π : Z ⟶ Sp F)
    [LocallyOfFiniteType π] (O : Z.Opens) [Smooth (O.ι ≫ π)] :
    have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian π
    IsFinite O.ι.fromNormalization ∧ ∀ x : O.ι.normalization,
      IsDomain (O.ι.normalization.Os x) ∧ IsIntegrallyClosed (O.ι.normalization.Os x) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian π
  exact ⟨nf_fromNormalization O.ι π, nn_normalization π O.ι⟩

#print axioms normal_finite
#print axioms nf_fromNormalization
#print axioms nn_normalization

end Positive.Whole
