import Q476.CurveFiniteNormalization

/-! The relative normalization in the generic point of an integral scheme
of finite type over a characteristic-zero field. -/

namespace Q476.CurveSchemeNormalization

open AlgebraicGeometry CategoryTheory

universe u

variable {Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral Y]

set_option backward.isDefEq.respectTransparency false in
/-- On a nonempty open, the pullback to the generic point has section ring
equal to the function field, as an algebra over the original sections. -/
theorem generic_sections (U : Y.Opens) [Nonempty U] :
    let f := Y.fromSpecStalk (genericPoint Y)
    letI := (f.app U).hom.toAlgebra
    Nonempty (Y.functionField ≃ₐ[Γ(Y, U)] Γ(Spec Y.functionField, f ⁻¹ᵁ U)) := by
  let f := Y.fromSpecStalk (genericPoint Y)
  let _ := (f.app U).hom.toAlgebra
  have mem : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have full : f ⁻¹ᵁ U = ⊤ := by
    apply top_unique
    intro x _
    apply (IsLocalRing.specializes_closedPoint x).mem_open (f ⁻¹ᵁ U).isOpen
    change Y.fromSpecStalk (genericPoint Y) (IsLocalRing.closedPoint Y.functionField) ∈ U
    rw [Scheme.fromSpecStalk_closedPoint]
    exact mem
  let e : Y.functionField ≅ Γ(Spec Y.functionField, f ⁻¹ᵁ U) :=
    (Scheme.ΓSpecIso Y.functionField).symm ≪≫
      (Spec Y.functionField).presheaf.mapIso (eqToIso full).op
  have commutes : f.app U = Y.germToFunctionField U ≫ e.hom :=
    Scheme.fromSpecStalk_app mem
  exact ⟨{ e.commRingCatIsoToRingEquiv with
    commutes' := fun x => congr($(commutes.symm) x) }⟩

set_option backward.isDefEq.respectTransparency false in
/-- Each nonempty normalized affine chart has integrally closed coordinate ring. -/
theorem normal_chart {U : Y.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    let f := Y.fromSpecStalk (genericPoint Y)
    IsIntegrallyClosed Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U) := by
  let f := Y.fromSpecStalk (genericPoint Y)
  let _ := (f.app U).hom.toAlgebra
  obtain ⟨e⟩ := generic_sections U
  have : IsFractionRing Γ(Y, U) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y U hU
  have : IsIntegrallyClosed (integralClosure Γ(Y, U) Y.functionField) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension Y.functionField
  exact IsIntegrallyClosed.of_equiv (e.mapIntegralClosure.toRingEquiv.trans
    (f.normalizationObjIso hU).symm.commRingCatIsoToRingEquiv)

set_option backward.isDefEq.respectTransparency false in
/-- Every stalk of the glued normalization is integrally closed. -/
theorem normal_stalk (Y : Scheme.{u}) [AlgebraicGeometry.IsIntegral Y] :
    let f := Y.fromSpecStalk (genericPoint Y)
    ∀ x : f.normalization, IsIntegrallyClosed (f.normalization.presheaf.stalk x) := by
  let f := Y.fromSpecStalk (genericPoint Y)
  change ∀ x : f.normalization, IsIntegrallyClosed (f.normalization.presheaf.stalk x)
  intro x
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⊤) (x := f.fromNormalization x) (by simp)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  let V := f.fromNormalization ⁻¹ᵁ U
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have : IsIntegrallyClosed Γ(f.normalization, V) := normal_chart hU
  have hV : IsAffineOpen V := hU.preimage f.fromNormalization
  let _ := f.normalization.presheaf.algebra_section_stalk (⟨x, hx⟩ : V)
  have := hV.isLocalization_stalk ⟨x, hx⟩
  exact isIntegrallyClosed_of_isLocalization _ (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors _)

variable {k : Type u} [Field k] [CharZero k]

set_option backward.isDefEq.respectTransparency false in
/-- The normalization in the generic point is finite over each affine chart. -/
theorem finite (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] :
    AlgebraicGeometry.IsFinite (Y.fromSpecStalk (genericPoint Y)).fromNormalization := by
  let f := Y.fromSpecStalk (genericPoint Y)
  refine { toIsAffineHom := inferInstance, finite_app := ?_ }
  intro U hU
  by_cases hu : Nonempty U
  · let scalar := (Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U (by simp)
    let _ : Algebra k Γ(Y, U) := scalar.hom.toAlgebra
    have : Algebra.FiniteType k Γ(Y, U) :=
      (s.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
        (RingHom.FiniteType.of_surjective _
          (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)
    let _ := (f.app U).hom.toAlgebra
    obtain ⟨e⟩ := generic_sections U
    have : IsFractionRing Γ(Y, U) Y.functionField :=
      functionField_isFractionRing_of_isAffineOpen Y U hU
    have := CurveFiniteNormalization.finite_in_fraction_field k Γ(Y, U) Y.functionField
    have bound : Module.Finite Γ(Y, U) (integralClosure Γ(Y, U)
        Γ(Spec Y.functionField, f ⁻¹ᵁ U)) := Module.Finite.equiv e.mapIntegralClosure.toLinearEquiv
    rw [f.fromNormalization_app hU, CommRingCat.hom_comp]
    exact (RingHom.Finite.of_surjective _
      (f.normalizationObjIso hU).symm.commRingCatIsoToRingEquiv.surjective).comp
        (RingHom.finite_algebraMap.mpr bound)
  · have empty : U = ⊥ := bot_unique fun x hx => (hu ⟨⟨x, hx⟩⟩).elim
    subst U
    have : Subsingleton Γ(f.normalization, f.fromNormalization ⁻¹ᵁ ⊥) := by
      rw [show f.fromNormalization ⁻¹ᵁ (⊥ : Y.Opens) = ⊥ by simp]
      infer_instance
    exact RingHom.Finite.of_surjective _ fun _ => ⟨0, Subsingleton.elim _ _⟩

/-- The generic factorization is the input for lifting rational maps to
the normalization of a periodic curve. -/
theorem exists_normalization (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] :
    ∃ (N : Scheme.{u}) (ν : N ⟶ Y) (q : Spec Y.functionField ⟶ N),
      AlgebraicGeometry.IsIntegral N ∧ AlgebraicGeometry.IsFinite ν ∧ IsDominant q ∧
      q ≫ ν = Y.fromSpecStalk (genericPoint Y) ∧
      ∀ x : N, IsIntegrallyClosed (N.presheaf.stalk x) := by
  let f := Y.fromSpecStalk (genericPoint Y)
  exact ⟨f.normalization, f.fromNormalization, f.toNormalization, inferInstance, finite s,
    inferInstance, f.toNormalization_fromNormalization, normal_stalk Y⟩

end Q476.CurveSchemeNormalization
