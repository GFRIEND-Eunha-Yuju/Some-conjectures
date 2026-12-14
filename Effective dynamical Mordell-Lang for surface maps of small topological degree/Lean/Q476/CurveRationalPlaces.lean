import Q476.CurveRationalGraph
import Q476.CurvePlaceProjection

namespace Q476.CurveRationalGraph

open Q476.Algo AlgebraicCurve Filter

variable {L F : Type*} [Field L] [Field F] [Algebra L F] [IsCurveOver L F]
  [IsAlgClosed L] {d : ℕ}

def Represented (ν : Place L F → NormalPoint L d) (f : F) : Prop :=
  ∃ p q : PolyExpr (Fin d) L, ∀ᶠ v in cofinite,
    q.value (ν v).val ≠ 0 ∧ v.HasValue f (p.value (ν v).val / q.value (ν v).val)

omit [IsAlgClosed L] in
theorem almost_unit {f : F} (hf : f ≠ 0) :
    ∀ᶠ v : Place L F in cofinite, v.ord f = 0 := by
  obtain ⟨D, hD, _⟩ := HasPrincipalDivisors.exists_divisor (K := L) f hf
  change Set.Finite {v : Place L F | v.ord f ≠ 0}
  refine D.support.finite_toSet.subset ?_
  intro v hv
  exact Finsupp.mem_support_iff.mpr (by rw [hD v]; exact hv)

theorem represented_of_coordinates (ν : Place L F → NormalPoint L d) (a : Fin d → F)
    (gen : IntermediateField.adjoin L (Set.range a) = ⊤)
    (coords : ∀ i, ∀ᶠ v : Place L F in cofinite, v.HasValue (a i) ((ν v).val i))
    (f : F) : Represented ν f := by
  have hf : f ∈ IntermediateField.adjoin L (Set.range a) := by rw [gen]; exact trivial
  refine IntermediateField.adjoin_induction L (motive := fun x _ => Represented ν x)
    ?_ ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨i, rfl⟩
    refine ⟨.var i, .const 1, ?_⟩
    filter_upwards [coords i] with v hv
    exact ⟨one_ne_zero, by simpa only [PolyExpr.value, div_one] using hv⟩
  · intro c
    refine ⟨.const c, .const 1, Eventually.of_forall fun v => ?_⟩
    simpa [PolyExpr.value] using v.hasValue_algebraMap c
  · rintro x y _ _ ⟨p, q, hp⟩ ⟨r, s, hr⟩
    refine ⟨.add (.mul p s) (.mul q r), .mul q s, ?_⟩
    filter_upwards [hp, hr] with v hv hw
    simp only [PolyExpr.value]
    refine ⟨mul_ne_zero hv.1 hw.1, ?_⟩
    have eq := hv.2.add hw.2
    rw [div_add_div _ _ hv.1 hw.1] at eq
    exact eq
  · rintro x _ ⟨p, q, hp⟩
    by_cases zero : x = 0
    · refine ⟨.const 0, .const 1, Eventually.of_forall fun v => ?_⟩
      simpa [PolyExpr.value, zero] using v.hasValue_zero
    refine ⟨q, p, ?_⟩
    filter_upwards [hp, almost_unit (L := L) zero] with v hv hu
    have nz : p.value (ν v).val / q.value (ν v).val ≠ 0 := by
      intro h
      have hz := hv.2
      rw [h] at hz
      have alt := ((v.hasValue_iff_mem_and_eq_or_ord_sub_pos x 0).mp hz).2
      simp [zero, hu] at alt
    have inv := hv.2.inv nz
    rw [inv_div] at inv
    exact ⟨fun h => nz (by rw [h, zero_div]), inv⟩
  · rintro x y _ _ ⟨p, q, hp⟩ ⟨r, s, hr⟩
    refine ⟨.mul p r, .mul q s, ?_⟩
    filter_upwards [hp, hr] with v hv hw
    simp only [PolyExpr.value]
    exact ⟨mul_ne_zero hv.1 hw.1, by simpa only [div_mul_div_comm] using hv.2.mul hw.2⟩

omit [IsCurveOver L F] [IsAlgClosed L] in
theorem rational_of_hasValue (ν : Place L F → NormalPoint L d)
    (represented : ∀ f : F, Represented ν f)
    (t : Place L F → L) (f : F)
    (value : ∀ᶠ v : Place L F in cofinite, v.HasValue f (t v)) :
    Rational ν t := by
  obtain ⟨p, q, hp⟩ := represented f
  refine ⟨p, q, ?_⟩
  filter_upwards [hp, value] with v hv ht
  exact ⟨hv.1, Option.some.inj ((CurvePlaceProjection.eval_of_value ht).symm.trans
    (CurvePlaceProjection.eval_of_value hv.2))⟩

end Q476.CurveRationalGraph
