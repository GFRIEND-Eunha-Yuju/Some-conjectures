import Q478.AffineClasses

/-!
# Finite étale Kummer torsors in Example 5.2

For a unit `a` with `2` invertible, the algebra of `z² = a` is finite étale. The
translation by a root gives an isomorphism on tensor products and hence on scheme
pullbacks. Over `ℤ[1/2]` a single cover obtained by adjoining roots of `-1` and `2`
splits the integral models of all twelve entries. Its generic fibre trivializes
the torsor of every eligible rational pair.
-/

namespace Q478.Twelve

noncomputable section

open QuadraticAlgebra
open scoped TensorProduct

universe u

section Etale

variable {R : Type u} [CommRing R] {a : R}

theorem kummer_omega_unit (ha : IsUnit a) : IsUnit (ω : KummerAlg a) := by
  rw [← isUnit_pow_iff (by decide : 2 ≠ 0), kummer_omega_sq]
  exact ha.map (algebraMap R (KummerAlg a))

/-- The root is a unit, so the differential relation `2z dz = 0` implies `dz = 0`. -/
theorem kummer_etale (h₂ : IsUnit (2 : R)) (ha : IsUnit a) : Algebra.Etale R (KummerAlg a) := by
  have h₂' : IsUnit (2 : KummerAlg a) := by
    simpa only [map_ofNat] using h₂.map (algebraMap R (KummerAlg a))
  have : Algebra.FinitePresentation R (KummerAlg a) := (kummer_fppf_trivialization ha).2.1
  have : Algebra.FormallyUnramified R (KummerAlg a) := by
    let D := KaehlerDifferential.D R (KummerAlg a)
    have hω : D ω = 0 := by
      apply (h₂'.mul (kummer_omega_unit ha)).smul_eq_zero.mp
      rw [two_mul, add_smul, ← D.leibniz, ← sq, kummer_omega_sq, D.map_algebraMap]
    rw [Algebra.formallyUnramified_iff]
    suffices (⊤ : Submodule (KummerAlg a) (KaehlerDifferential R (KummerAlg a))) ≤ ⊥ from
      (subsingleton_iff_forall_eq 0).mpr fun y ↦ this trivial
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    change D z = 0
    rw [← re_smul_add_im_smul z, map_add, D.map_smul, D.map_smul,
      D.map_one_eq_zero, hω, smul_zero, smul_zero, add_zero]
  exact Algebra.Etale.of_formallyUnramified_of_flat

end Etale

namespace KummerCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The structure morphism of the affine `R`-scheme with coordinate ring `A`. -/
abbrev projection (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))

/-- A finite étale surjective morphism on the actual spectra. -/
def FiniteEtaleCover (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] : Prop :=
  IsFinite (projection R A) ∧ Etale (projection R A) ∧ Surjective (projection R A)

theorem finiteEtaleCover_of_algebra {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (hf : Module.Finite R A) (he : Algebra.Etale R A) (hs : Module.FaithfullyFlat R A) :
    FiniteEtaleCover R A := by
  refine ⟨(IsFinite.SpecMap_iff _).mpr ?_, (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ?_,
    ((flat_and_surjective_SpecMap_iff _).mpr ?_).2⟩
  · exact RingHom.finite_algebraMap.mpr hf
  · exact RingHom.etale_algebraMap.mpr he
  · exact RingHom.faithfullyFlat_algebraMap_iff.mpr hs

theorem finiteEtaleCover {R : Type u} [CommRing R] {a : R} (h₂ : IsUnit (2 : R))
    (ha : IsUnit a) : FiniteEtaleCover R (KummerAlg a) :=
  finiteEtaleCover_of_algebra inferInstance (kummer_etale h₂ ha) (kummerTorsor ha).flat

/-! ## The principal isomorphism on coordinate rings -/

section Translation

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {a : R}

/-- The coordinate `1 ⊗ z` after an arbitrary base change. -/
def root (S : Type u) [CommRing S] [Algebra R S] (a : R) : S ⊗[R] KummerAlg a :=
  1 ⊗ₜ[R] ω

theorem root_sq (S : Type u) [CommRing S] [Algebra R S] (a : R) :
    root S a ^ 2 = algebraMap R (S ⊗[R] KummerAlg a) a :=
  kummer_point_sq (Algebra.TensorProduct.includeRight (A := S))

private theorem hom_ext {T : Type u} [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] {f g : S ⊗[R] KummerAlg a →ₐ[S] T} (h : f (root S a) = g (root S a)) :
    f = g := by
  apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
  exact QuadraticAlgebra.algHom_ext h

private def atRoot (S : Type u) [CommRing S] [Algebra R S] (a : R) {T : Type u} [CommRing T]
    [Algebra R T] [Algebra S T] [IsScalarTower R S T] (z : T) (hz : z ^ 2 = algebraMap R T a) :
    S ⊗[R] KummerAlg a →ₐ[S] T :=
  Algebra.TensorProduct.liftEquivRight R S (KummerAlg a) T
    (QuadraticAlgebra.lift ⟨z, by
      rw [← sq, hz, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]⟩)

private theorem atRoot_root {T : Type u} [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (z : T) (hz : z ^ 2 = algebraMap R T a) :
    atRoot S a z hz (root S a) = z := by
  simp [atRoot, root]

/-- Translation by a unit root `x` over `S`, sending `z` to `x u` for `u² = 1`.
The inverse sends `u` to `x⁻¹ z`. -/
def translation (x : Sˣ) (hx : (x : S) ^ 2 = algebraMap R S a) :
    S ⊗[R] KummerAlg a ≃ₐ[S] S ⊗[R] KummerAlg (1 : R) := by
  let f := atRoot S a (algebraMap S _ (x : S) * root S (1 : R)) (by
    rw [mul_pow, root_sq, map_one, mul_one, ← map_pow, hx, ← IsScalarTower.algebraMap_apply])
  let g := atRoot S (1 : R) (algebraMap S _ (↑x⁻¹ : S) * root S a) (by
    rw [mul_pow, root_sq, IsScalarTower.algebraMap_apply R S, ← hx, ← map_pow, ← map_mul,
      ← mul_pow, Units.inv_mul, one_pow, map_one, map_one])
  refine AlgEquiv.ofAlgHom f g (hom_ext ?_) (hom_ext ?_)
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, atRoot_root, map_mul, AlgHom.commutes]
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, atRoot_root, map_mul, AlgHom.commutes]
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem translation_root (x : Sˣ) (hx : (x : S) ^ 2 = algebraMap R S a) :
    translation x hx (root S a) = algebraMap S _ (x : S) * root S (1 : R) := by
  simp [translation, atRoot_root]

/-- The μ₂-action on the base change, obtained by restricting to the original root
algebra, acting there, and using the universal property of the tensor product. -/
def baseAct {T : Type u} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (v : T) (hv : v ^ 2 = 1) (f : S ⊗[R] KummerAlg a →ₐ[S] T) :
    S ⊗[R] KummerAlg a →ₐ[S] T :=
  Algebra.TensorProduct.liftEquivRight R S (KummerAlg a) T
    (muTwoAct v hv ((f.restrictScalars R).comp Algebra.TensorProduct.includeRight))

theorem baseAct_root {T : Type u} [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (v : T) (hv : v ^ 2 = 1) (f : S ⊗[R] KummerAlg a →ₐ[S] T) :
    baseAct v hv f (root S a) = v * f (root S a) := by
  simp [baseAct, root]

/-- Equivariance of a tensor-product isomorphism on all test algebras over `S`. -/
def Equivariant {b : R} (e : S ⊗[R] KummerAlg a ≃ₐ[S] S ⊗[R] KummerAlg b) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (v : T) (hv : v ^ 2 = 1) (f : S ⊗[R] KummerAlg b →ₐ[S] T),
    (baseAct v hv f).comp e.toAlgHom = baseAct v hv (f.comp e.toAlgHom)

theorem translation_equivariant (x : Sˣ) (hx : (x : S) ^ 2 = algebraMap R S a) :
    Equivariant (translation x hx) := by
  intro T _ _ _ _ v hv f
  apply hom_ext
  rw [baseAct_root, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    translation_root, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, baseAct_root,
    mul_left_comm]

/-- Over the torsor itself, the tautological root translates μ₂ onto the second factor. -/
def principal (ha : IsUnit a) :
    KummerAlg a ⊗[R] KummerAlg a ≃ₐ[KummerAlg a] KummerAlg a ⊗[R] KummerAlg (1 : R) :=
  translation (kummer_omega_unit ha).unit (by rw [IsUnit.unit_spec, kummer_omega_sq])

/-- The map to the second copy is precisely the μ₂-action on the universal point. -/
theorem principal_snd (ha : IsUnit a) :
    ((principal ha).toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight =
      muTwoAct (root (KummerAlg a) (1 : R)) (by rw [root_sq, map_one])
        (Algebra.TensorProduct.includeLeft (R := R)) := by
  apply QuadraticAlgebra.algHom_ext
  rw [muTwoAct_omega]
  change principal ha (root (KummerAlg a) a) = _
  rw [principal, translation_root, IsUnit.unit_spec, mul_comm]
  rfl

end Translation

/-! ## The principal isomorphism on scheme pullbacks -/

section Scheme

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B]

/-- Transport a base-changed algebra isomorphism to the fibre products of spectra. -/
def pullbackIso (e : S ⊗[R] A ≃ₐ[S] S ⊗[R] B) :
    pullback (projection R S) (projection R B) ≅ pullback (projection R S) (projection R A) :=
  pullbackSpecIso R S B ≪≫ Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso R S A).symm

theorem pullbackIso_fst (e : S ⊗[R] A ≃ₐ[S] S ⊗[R] B) :
    (pullbackIso e).hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
  have h : e.toAlgHom.toRingHom.comp (algebraMap S (S ⊗[R] A)) = algebraMap S (S ⊗[R] B) :=
    RingHom.ext fun x ↦ e.commutes x
  simp only [pullbackIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, projection,
    pullbackSpecIso_inv_fst']
  change (pullbackSpecIso R S B).hom ≫ Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] A))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h, pullbackSpecIso_hom_fst']

theorem pullbackIso_snd (e : S ⊗[R] A ≃ₐ[S] S ⊗[R] B) :
    (pullbackIso e).hom ≫ pullback.snd _ _ = (pullbackSpecIso R S B).hom ≫
      Spec.map (CommRingCat.ofHom (((e.toAlgHom.restrictScalars R).comp
        Algebra.TensorProduct.includeRight).toRingHom)) := by
  simp only [pullbackIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, projection,
    pullbackSpecIso_inv_snd]
  change (pullbackSpecIso R S B).hom ≫ Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A)).toRingHom) = _
  rw [← Spec.map_comp]
  rfl

variable {a : R}

/-- The action morphism `(z,u) ↦ uz` of μ₂ on the Kummer scheme. -/
def action (a : R) : pullback (projection R (KummerAlg a)) (projection R (KummerAlg (1 : R))) ⟶
    Spec (.of (KummerAlg a)) :=
  (pullbackSpecIso R (KummerAlg a) (KummerAlg (1 : R))).hom ≫
    Spec.map (CommRingCat.ofHom (muTwoAct (root (KummerAlg a) (1 : R)) (by rw [root_sq, map_one])
      (Algebra.TensorProduct.includeLeft (R := R))).toRingHom)

/-- The principal map `P × μ₂ ⟶ P × P` is an isomorphism with first projection
unchanged and second projection given by the action. -/
theorem principal_spec (ha : IsUnit a) :
    ∃ e : pullback (projection R (KummerAlg a)) (projection R (KummerAlg (1 : R))) ≅
        pullback (projection R (KummerAlg a)) (projection R (KummerAlg a)),
      e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧ e.hom ≫ pullback.snd _ _ = action a := by
  refine ⟨pullbackIso (principal ha), pullbackIso_fst _, ?_⟩
  rw [pullbackIso_snd, principal_snd]
  rfl

theorem action_over (a : R) :
    action a ≫ projection R (KummerAlg a) = pullback.fst _ _ ≫ projection R (KummerAlg a) := by
  let f := muTwoAct (root (KummerAlg a) (1 : R)) (by rw [root_sq, map_one])
    (Algebra.TensorProduct.includeLeft (R := R))
  have h : f.toRingHom.comp (algebraMap R (KummerAlg a)) =
      (algebraMap (KummerAlg a) (KummerAlg a ⊗[R] KummerAlg (1 : R))).comp
        (algebraMap R (KummerAlg a)) :=
    RingHom.ext fun x ↦ (f.commutes x).trans (IsScalarTower.algebraMap_apply _ _ _ x)
  change ((pullbackSpecIso R (KummerAlg a) (KummerAlg (1 : R))).hom ≫
    Spec.map (CommRingCat.ofHom f.toRingHom)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (KummerAlg a))) = _
  rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h,
    CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc, pullbackSpecIso_hom_fst']

/-- The canonical map `(z,u) ↦ (z,uz)` of schemes, defined even for nonunits `a`. -/
def principalMap (a : R) :
    pullback (projection R (KummerAlg a)) (projection R (KummerAlg (1 : R))) ⟶
      pullback (projection R (KummerAlg a)) (projection R (KummerAlg a)) :=
  pullback.lift (pullback.fst _ _) (action a) (action_over a).symm

theorem principalMap_isIso (ha : IsUnit a) : IsIso (principalMap a) := by
  obtain ⟨e, hf, hs⟩ := principal_spec ha
  have h : principalMap a = e.hom := by
    apply pullback.hom_ext
    · rw [principalMap, pullback.lift_fst, hf]
    · rw [principalMap, pullback.lift_snd, hs]
  rw [h]
  infer_instance

/-- A μ₂-equivariant isomorphism of the base-changed coordinate algebras, with the
induced isomorphism of scheme pullbacks commuting with projection to `Spec S`. -/
def TrivialOver (S : Type u) [CommRing S] [Algebra R S] (a : R) : Prop :=
  ∃ e : S ⊗[R] KummerAlg a ≃ₐ[S] S ⊗[R] KummerAlg (1 : R),
    Equivariant e ∧ (pullbackIso e).hom ≫ pullback.fst _ _ = pullback.fst _ _

theorem trivialOver_of_root (x : Sˣ) (hx : (x : S) ^ 2 = algebraMap R S a) :
    TrivialOver S a :=
  ⟨translation x hx, translation_equivariant x hx, pullbackIso_fst _⟩

theorem TrivialOver.spec (h : TrivialOver S a) :
    ∃ i : pullback (projection R S) (projection R (KummerAlg (1 : R))) ≅
        pullback (projection R S) (projection R (KummerAlg a)),
      i.hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
  obtain ⟨e, _, he⟩ := h
  exact ⟨pullbackIso e, he⟩

end Scheme

/-! ## A common finite étale cover for all the dyadic units -/

/-- Adjoin `i² = -1` to the integral base. -/
abbrev Imaginary := KummerAlg (-1 : DyadicInt)

/-- Adjoin `t² = 2` after adjoining `i`. This ring is independent of the list entry. -/
abbrev Splitting := KummerAlg (2 : Imaginary)

theorem splitting_algebra : Module.Finite DyadicInt Splitting ∧ Algebra.Etale DyadicInt Splitting ∧
    Module.FaithfullyFlat DyadicInt Splitting := by
  have hi : IsUnit (-1 : DyadicInt) := isUnit_one.neg
  have ht : IsUnit (2 : Imaginary) := by
    simpa only [map_ofNat] using dyadic_two_isUnit.map (algebraMap DyadicInt Imaginary)
  have : Algebra.Etale DyadicInt Imaginary := kummer_etale dyadic_two_isUnit hi
  have : Algebra.Etale Imaginary Splitting := kummer_etale ht ht
  have : Module.FaithfullyFlat DyadicInt Imaginary := (kummerTorsor hi).flat
  have : Module.FaithfullyFlat Imaginary Splitting := (kummerTorsor ht).flat
  exact ⟨Module.Finite.trans Imaginary _, Algebra.Etale.comp _ Imaginary _,
    Module.FaithfullyFlat.trans _ Imaginary _⟩

theorem splitting_cover : FiniteEtaleCover DyadicInt Splitting :=
  finiteEtaleCover_of_algebra splitting_algebra.1 splitting_algebra.2.1 splitting_algebra.2.2

theorem splitting_free : Module.Free DyadicInt Splitting :=
  Module.Free.trans (S := Imaginary)

theorem splitting_rank : Module.finrank DyadicInt Splitting = 4 := by
  rw [← Module.finrank_mul_finrank DyadicInt Imaginary Splitting,
    finrank_eq_two, finrank_eq_two]

private theorem four_roots {a : DyadicInt}
    (ha : (a : ℚ) = 1 ∨ (a : ℚ) = -1 ∨ (a : ℚ) = 2 ∨ (a : ℚ) = -2) :
    ∃ z : Splitting, z ^ 2 = algebraMap DyadicInt Splitting a := by
  let i := algebraMap Imaginary Splitting ω
  have hi : i ^ 2 = -1 := by simp [i, ← map_pow, kummer_omega_sq]
  have ht : (ω : Splitting) ^ 2 = 2 := by rw [kummer_omega_sq, map_ofNat]
  rcases ha with h | h | h | h
  · have he : a = 1 := Subtype.ext (by simpa using h)
    exact ⟨1, by rw [he, map_one, one_pow]⟩
  · have he : a = -1 := Subtype.ext (by simpa using h)
    exact ⟨i, by rw [he, map_neg, map_one, hi]⟩
  · have he : a = 2 := Subtype.ext (by
      change (a : ℚ) = dyadicRing.val 2
      rw [map_ofNat, h])
    exact ⟨ω, by rw [he, map_ofNat, ht]⟩
  · have he : a = -2 := Subtype.ext (by
      change (a : ℚ) = dyadicRing.val (-2)
      rw [map_neg, map_ofNat, h])
    exact ⟨i * ω, by rw [mul_pow, hi, ht, neg_one_mul, he, map_neg, map_ofNat]⟩

/-- Every unit of the dyadic base becomes a square of a unit on this same cover. -/
theorem unit_root (u : DyadicIntˣ) :
    ∃ x : Splittingˣ, (x : Splitting) ^ 2 = algebraMap DyadicInt Splitting u := by
  obtain ⟨p, ⟨hp, _, v, hv⟩, _⟩ := integral_unit_exactly_once (-1) ((u : DyadicInt) : ℚ)
    ((integral_parameters _).mpr (Or.inl rfl)) ⟨u, rfl⟩
  obtain ⟨a, ha⟩ := (integral_listed_valid _ _ hp).2.1
  have he : (u : DyadicInt) = a * (v : DyadicInt) ^ 2 :=
    Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow, ha, hv])
  obtain ⟨z, hz⟩ := four_roots (a := a) (by rw [ha]; exact ((mem_iff _ _).mp hp).2)
  let y := z * algebraMap DyadicInt Splitting v
  have hy : y ^ 2 = algebraMap DyadicInt Splitting u := by
    rw [he, map_mul, map_pow, ← hz, ← mul_pow]
  have hy' : IsUnit y := by
    rw [← isUnit_pow_iff (by decide : 2 ≠ 0), hy]
    exact u.isUnit.map _
  exact ⟨hy'.unit, by rw [IsUnit.unit_spec, hy]⟩

/-- Over any algebra containing a unit root, the original torsor extends to the
trivial one in the equivariant universal-property sense of `IsScalarExtension`. -/
theorem trivializes_of_root {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] (Q : AffineMuTwoTorsor R B) {a : R} (ha : Q.HasModel a)
    (x : Sˣ) (hx : (x : S) ^ 2 = algebraMap R S a) :
    Q.IsScalarExtension (kummerTorsor (isUnit_one : IsUnit (1 : S))) := by
  rw [Q.isScalarExtension_iff _ ha, kummerTorsor_hasModel_iff, kummerIso_iff_unit]
  exact ⟨x, by rw [one_mul, hx]⟩

/-- Every affine μ₂-torsor on the dyadic base is finite étale and is trivialized by
the same rank-four cover, even without choosing a presentation in the statement. -/
theorem all_dyadic_torsors {B : Type} [CommRing B] [Algebra DyadicInt B]
    (Q : AffineMuTwoTorsor DyadicInt B) :
    Module.Finite DyadicInt B ∧ Algebra.Etale DyadicInt B ∧ FiniteEtaleCover DyadicInt B ∧
      Q.IsScalarExtension (kummerTorsor (isUnit_one : IsUnit (1 : Splitting))) := by
  let : IsPrincipalIdealRing DyadicInt := dyadicSubalgebra_pid
  obtain ⟨a, ha⟩ := Q.exists_model
  obtain ⟨x, hx⟩ := unit_root a
  have hs := trivializes_of_root Q ha x hx
  obtain ⟨e, _⟩ := ha
  have hf : Module.Finite DyadicInt B := Module.Finite.equiv e.toLinearEquiv
  have : Algebra.Etale DyadicInt (KummerAlg (a : DyadicInt)) :=
    kummer_etale dyadic_two_isUnit a.isUnit
  have he := Algebra.Etale.of_equiv e
  exact ⟨hf, he, finiteEtaleCover_of_algebra hf he Q.flat, hs⟩

theorem dyadic_trivialized (a : DyadicIntˣ) : TrivialOver Splitting (a : DyadicInt) := by
  obtain ⟨x, hx⟩ := unit_root a
  exact trivialOver_of_root x hx

/-! ## Integral models of the actual rational pairs -/

section Induced

variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra S A]
  (a : Rˣ) (P : AffineMuTwoTorsor S A)

/-- Equivariant scalar extension to the prescribed torsor. The algebra structure
on its coordinate ring factors through `S`, as in `ExtendsFrom`. -/
def Induces : Prop :=
  let : Algebra R A := Algebra.compHom A (algebraMap R S)
  let : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  (kummerTorsor a.isUnit).IsScalarExtension P

theorem induces_iff : Induces a P ↔ P.HasModel (algebraMap R S a) := by
  let : Algebra R A := Algebra.compHom A (algebraMap R S)
  let : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (kummerTorsor a.isUnit).isScalarExtension_iff P
    ((AffineMuTwoTorsor.kummer_equivIso_iff a.isUnit _).mp (.refl _))

end Induced

/-- A chart point and a Kummer model inducing both factors of `X`. The model is
finite étale surjective, its canonical principal map is invertible, and the common
cover trivializes it equivariantly. -/
def IntegralModel (X : RationalAffinePair) (g : LegendreRing →ₐ[DyadicInt] DyadicInt)
    (a : DyadicIntˣ) : Prop :=
  genericPoint g = X.point ∧ Induces a X.torsor ∧
    FiniteEtaleCover DyadicInt (KummerAlg (a : DyadicInt)) ∧
    IsIso (principalMap (a : DyadicInt)) ∧ TrivialOver Splitting (a : DyadicInt)

theorem integralModel_iff (X : RationalAffinePair) (g : LegendreRing →ₐ[DyadicInt] DyadicInt)
    (a : DyadicIntˣ) :
    IntegralModel X g a ↔ genericPoint g = X.point ∧ X.torsor.HasModel ((a : DyadicInt) : ℚ) := by
  rw [IntegralModel, induces_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, finiteEtaleCover dyadic_two_isUnit a.isUnit,
    principalMap_isIso a.isUnit, dyadic_trivialized a⟩⟩

/-- Requiring an integral model with these geometric properties preserves exactly
the original eligibility condition on arbitrary affine pairs. -/
theorem eligible_iff_integralModel (X : RationalAffinePair) :
    X.Eligible ↔ ∃ g a, IntegralModel X g a := by
  simp only [RationalAffinePair.Eligible, RationalLegendrePoint.Extends, X.torsor.extends_iff,
    integralModel_iff]
  exact ⟨fun ⟨⟨g, hg⟩, ⟨a, ha⟩⟩ ↦ ⟨g, a, hg, ha⟩, fun ⟨g, a, hg, ha⟩ ↦ ⟨⟨g, hg⟩, ⟨a, ha⟩⟩⟩

theorem integralModel_class_iff (X : EligibleAffinePair) (g : LegendreRing →ₐ[DyadicInt] DyadicInt)
    (a : DyadicIntˣ) :
    IntegralModel X.val g a ↔
      integralToAffineClasses (g, (a : UnitSquareClasses)) = affineClassOf X :=
  (integralModel_iff _ _ _).trans (integralToAffineClasses_eq_iff g a X).symm

/-- For the exact two coordinates in a list entry, the integral point and unit are
unique. This does not assert uniqueness of the trivializing isomorphism. -/
theorem listed_model (p : AffineEntry) :
    ∃! m : (LegendreRing →ₐ[DyadicInt] DyadicInt) × DyadicIntˣ,
      (m.1 legendreCoord : ℚ) = p.val.1 ∧ ((m.2 : DyadicInt) : ℚ) = p.val.2 ∧
      IntegralModel (listedAffinePair p).val m.1 m.2 := by
  obtain ⟨⟨g, hg⟩, ⟨a, ha⟩, _⟩ := integral_listed_valid _ _ p.property
  refine ⟨(g, a), ⟨hg, ha, (integralModel_iff _ g a).mpr ⟨?_, ?_⟩⟩, ?_⟩
  · exact rational_legendre_point_ext (hg.trans (listedAffinePair_coord p).symm)
  · rw [ha]
    exact ((listedAffinePair_isIso_iff p _).mp (RationalAffinePair.isIso_equivalence.refl _)).2
  · rintro ⟨g', a'⟩ ⟨hg', ha', _⟩
    exact Prod.ext (legendre_point_ext (Subtype.ext (hg'.trans hg.symm)))
      (Units.ext (Subtype.ext (ha'.trans ha.symm)))

/-! ## The generic fibre of the common cover -/

/-- The actual base change of the common cover to the rationals. -/
abbrev GenericSplitting := ℚ ⊗[DyadicInt] Splitting

theorem generic_cover : FiniteEtaleCover ℚ GenericSplitting := by
  obtain ⟨hf, he, hs⟩ := splitting_algebra
  exact finiteEtaleCover_of_algebra inferInstance inferInstance inferInstance

theorem generic_rank : Module.finrank ℚ GenericSplitting = 4 := by
  have : Module.Free DyadicInt Splitting := splitting_free
  change Module.finrank ℚ (ℚ ⊗[DyadicInt] Splitting) = 4
  rw [Module.finrank_baseChange, splitting_rank]

theorem generic_root (a : DyadicIntˣ) :
    ∃ x : GenericSplittingˣ, (x : GenericSplitting) ^ 2 =
      algebraMap ℚ GenericSplitting ((a : DyadicInt) : ℚ) := by
  obtain ⟨x, hx⟩ := unit_root a
  let i : Splitting →ₐ[DyadicInt] GenericSplitting := Algebra.TensorProduct.includeRight
  refine ⟨Units.map i.toMonoidHom x, ?_⟩
  change i (x : Splitting) ^ 2 = algebraMap ℚ GenericSplitting (algebraMap DyadicInt ℚ a)
  rw [← map_pow, hx, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

/-- No presentation is needed to trivialize the rational torsor of an eligible pair. -/
theorem eligible_generic_trivialized (X : EligibleAffinePair) :
    X.val.torsor.IsScalarExtension (kummerTorsor (isUnit_one : IsUnit (1 : GenericSplitting))) := by
  obtain ⟨a, ha⟩ := X.val.torsor.extends_iff.mp X.property.2
  obtain ⟨x, hx⟩ := generic_root a
  exact trivializes_of_root X.val.torsor ha x hx

theorem listed_generic_trivialized (p : AffineEntry) : TrivialOver GenericSplitting p.val.2 := by
  obtain ⟨a, ha⟩ := (integral_listed_valid _ _ p.property).2.1
  obtain ⟨x, hx⟩ := generic_root a
  rw [ha] at hx
  exact trivialOver_of_root x hx

/-- The twelve classes and their bijective enumeration. One finite étale surjection
of rank four trivializes all the integral models, and its generic fibre trivializes
all the listed rational torsors. -/
theorem twelve_finite_etale :
    Nat.card AffineClasses = 12 ∧ Function.Bijective listedAffineClass ∧
    Module.finrank DyadicInt Splitting = 4 ∧ FiniteEtaleCover DyadicInt Splitting ∧
    Module.finrank ℚ GenericSplitting = 4 ∧ FiniteEtaleCover ℚ GenericSplitting ∧
    ∀ p : AffineEntry, TrivialOver GenericSplitting p.val.2 ∧
      ∃! m : (LegendreRing →ₐ[DyadicInt] DyadicInt) × DyadicIntˣ,
        (m.1 legendreCoord : ℚ) = p.val.1 ∧ ((m.2 : DyadicInt) : ℚ) = p.val.2 ∧
        IntegralModel (listedAffinePair p).val m.1 m.2 :=
  ⟨affineClasses_card, listedAffineClass_bijective, splitting_rank, splitting_cover, generic_rank,
    generic_cover, fun p ↦ ⟨listed_generic_trivialized p, listed_model p⟩⟩

end KummerCover

end

end Q478.Twelve
