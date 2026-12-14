import Q472.Spectrum.Field

/-!
Section 3 of Q472. Present the common splitting field by the minimal
polynomial of an integral primitive element. This is an existence result
for the field presentation, independent of the enumeration of roots.
-/

namespace Q472.FieldModel.Primitive

open Q472.Spectrum.FieldData

/-- Clearing the denominator of a primitive element preserves the field. -/
theorem exists_integral_generator (K : Type*) [Field K] [NumberField K] :
    ∃ x : K, IsIntegral ℤ x ∧ IntermediateField.adjoin ℚ {x} = ⊤ := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) x (IsIntegral.of_finite ℚ x)
  refine ⟨m • x, hm, ?_⟩
  have hq : ((m : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero m)
  have hscale : m • x = x * algebraMap ℚ K ((m : ℤ) : ℚ) := by
    rw [Submonoid.smul_def, zsmul_eq_mul, map_intCast, mul_comm]
  rw [hscale]
  exact (IntermediateField.adjoin_simple_mul_algebraMap (F := ℚ) x _ hq).trans hx

/-- A monic integral presentation for any number field. -/
theorem exists_integral_model (K : Type*) [Field K] [NumberField K] :
    ∃ p : Polynomial ℤ, p.Monic ∧ 0 < p.natDegree ∧
      Irreducible (p.map (Int.castRingHom ℚ)) ∧
      Nonempty (K ≃ₐ[ℚ] AdjoinRoot (p.map (Int.castRingHom ℚ))) := by
  obtain ⟨x, hx, hgen⟩ := exists_integral_generator K
  have hmap : (minpoly ℤ x).map (Int.castRingHom ℚ) = minpoly ℚ x := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from Subsingleton.elim _ _]
    exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx).symm
  refine ⟨minpoly ℤ x, minpoly.monic hx, minpoly.natDegree_pos hx, ?_, ?_⟩
  · rw [hmap]
    exact minpoly.irreducible (IsIntegral.of_finite ℚ x)
  · rw [hmap]
    exact ⟨((IntermediateField.adjoinRootEquivAdjoin ℚ (IsIntegral.of_finite ℚ x)).trans
      ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)).symm⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem transport_splits {K L : Type*} [Field K] [Field L] [CharZero K]
    [CharZero L] (e : K →+* L) (A : Matrix ι ι ℤ)
    (h : (operator (K := K) A).charpoly.Splits) :
    (operator (K := L) A).charpoly.Splits := by
  rw [operator_charpoly] at h ⊢
  have he := h.map e
  rw [Polynomial.map_map, show e.comp (Int.castRingHom K) = Int.castRingHom L from
    Subsingleton.elim _ _] at he
  exact he

/-- The two integer actions split over the same simple field presentation. -/
theorem exists_model (A B : Matrix ι ι ℤ) :
    ∃ p : Polynomial ℤ, p.Monic ∧ 0 < p.natDegree ∧
      ∃ hi : Irreducible (p.map (Int.castRingHom ℚ)),
        letI : Fact (Irreducible (p.map (Int.castRingHom ℚ))) := ⟨hi⟩
        letI : CharZero (AdjoinRoot (p.map (Int.castRingHom ℚ))) :=
          charZero_of_injective_algebraMap
            (algebraMap ℚ (AdjoinRoot (p.map (Int.castRingHom ℚ)))).injective
        (operator (K := AdjoinRoot (p.map (Int.castRingHom ℚ))) A).charpoly.Splits ∧
        (operator (K := AdjoinRoot (p.map (Int.castRingHom ℚ))) B).charpoly.Splits := by
  obtain ⟨p, hm, hd, hi, ⟨e⟩⟩ := exists_integral_model (commonField A B)
  refine ⟨p, hm, hd, hi, ?_⟩
  letI : Fact (Irreducible (p.map (Int.castRingHom ℚ))) := ⟨hi⟩
  letI : CharZero (AdjoinRoot (p.map (Int.castRingHom ℚ))) :=
    charZero_of_injective_algebraMap
      (algebraMap ℚ (AdjoinRoot (p.map (Int.castRingHom ℚ)))).injective
  obtain ⟨ha, hb⟩ := operator_splits A B
  exact ⟨transport_splits e.toRingEquiv.toRingHom A ha,
    transport_splits e.toRingEquiv.toRingHom B hb⟩

end Q472.FieldModel.Primitive
