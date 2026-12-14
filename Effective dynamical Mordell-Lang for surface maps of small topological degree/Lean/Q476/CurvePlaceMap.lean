import Q476.CurveRationalPlaces
import Q476.GeomGenericIterate

/-! Specialization of a projective tuple at a place. Choosing the first
coordinate of least order among the nonzero functions gives a normalized
point directly. The construction is used only for geometric existence. -/

namespace Q476.CurvePlaceMap

open Q476.Algo AlgebraicCurve MvPolynomial Filter

variable {L F : Type*} [Field L] [Field F] [Algebra L F] {d : ℕ}
  (a : Fin d → F) (ha : ∃ i, a i = 1)

def Minimal (v : Place L F) (i : Fin d) : Prop :=
  a i ≠ 0 ∧ ∀ j, a j ≠ 0 → v.ord (a i) ≤ v.ord (a j)

private theorem exists_first (unit : ∃ i, a i = 1) (v : Place L F) :
    ∃ i, Minimal a v i ∧ ∀ j < i, ¬ Minimal a v j := by
  classical
  have nonempty : (Finset.univ.filter (fun i => a i ≠ 0)).Nonempty := by
    obtain ⟨k, hk⟩ := unit
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk]; exact one_ne_zero⟩⟩
  obtain ⟨i, hi, least⟩ := Finset.exists_min_image _ (fun j => v.ord (a j)) nonempty
  have attained : (Finset.univ.filter (Minimal a v)).Nonempty := by
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, ?_⟩⟩
    exact fun j hj => least j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  refine ⟨_, (Finset.mem_filter.mp (Finset.min'_mem _ attained)).2, ?_⟩
  intro j hj hm
  exact (not_le_of_gt hj) (Finset.min'_le (Finset.univ.filter (Minimal a v)) j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))

noncomputable def leading (v : Place L F) : Fin d :=
  Classical.choose (exists_first a ha v)

theorem leading_spec (v : Place L F) :
    Minimal a v (leading a ha v) ∧ ∀ j < leading a ha v, ¬ Minimal a v j :=
  Classical.choose_spec (exists_first a ha v)

theorem ratio_mem (v : Place L F) (i : Fin d) :
    a i / a (leading a ha v) ∈ v.toValuationSubring := by
  obtain ⟨hn, least⟩ := (leading_spec a ha v).1
  by_cases hi : a i = 0
  · rw [hi, zero_div]
    exact zero_mem _
  apply v.mem_of_ord_nonneg (div_ne_zero hi hn)
  rw [div_eq_mul_inv, v.ord_mul hi (inv_ne_zero hn), v.ord_inv, ← sub_eq_add_neg]
  exact sub_nonneg.mpr (least i hi)

theorem polynomial_value (v : Place L F) (b : Fin d → L)
    (value : ∀ i, v.HasValue (a i) (b i)) (p : MvPolynomial (Fin d) L) :
    v.HasValue (aeval a p) (eval b p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, eval_C]
    exact v.hasValue_algebraMap c
  | add p q hp hq =>
    rw [map_add, map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, eval_X]
    exact hp.mul (value i)

private theorem moving_coordinate (v : Place L F)
    (gen : IntermediateField.adjoin L (Set.range a) = ⊤) :
    ∃ i, ∀ c : L, a i ≠ algebraMap L F c := by
  by_contra! constant
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have member : t ∈ IntermediateField.adjoin L (Set.range a) := by rw [gen]; exact trivial
  have image : ∃ c : L, t = algebraMap L F c := by
    refine IntermediateField.adjoin_induction L
      (motive := fun x _ => ∃ c : L, x = algebraMap L F c) ?_ ?_ ?_ ?_ ?_ member
    · rintro _ ⟨i, rfl⟩
      exact constant i
    · exact fun c => ⟨c, rfl⟩
    · rintro x y _ _ ⟨u, rfl⟩ ⟨w, rfl⟩
      exact ⟨u + w, (map_add _ _ _).symm⟩
    · rintro x _ ⟨u, rfl⟩
      exact ⟨u⁻¹, (map_inv₀ _ _).symm⟩
    · rintro x y _ _ ⟨u, rfl⟩ ⟨w, rfl⟩
      exact ⟨u * w, (map_mul _ _ _).symm⟩
  obtain ⟨c, rfl⟩ := image
  rw [v.ord_algebraMap] at ht
  exact zero_ne_one ht

variable [IsCurveOver L F]

private theorem eventually_nonzero {f : F} (hf : f ≠ 0) :
    ∀ᶠ v : Place L F in cofinite, ¬ v.HasValue f 0 := by
  filter_upwards [CurveRationalGraph.almost_unit (L := L) hf] with v hv
  intro h
  have alt := ((v.hasValue_iff_mem_and_eq_or_ord_sub_pos f 0).mp h).2
  simp [hf, hv] at alt

variable [IsAlgClosed L]

noncomputable def ν (v : Place L F) : NormalPoint L d :=
  ⟨fun i => v.evalAt (a i / a (leading a ha v)), by
    obtain ⟨⟨hn, least⟩, first⟩ := leading_spec a ha v
    refine ⟨leading a ha v, ?_, ?_⟩
    · have h := CurvePlaceProjection.value_of_mem (ratio_mem a ha v (leading a ha v))
      apply h.unique
      rw [div_self hn]
      exact v.hasValue_one
    · intro j hj
      by_contra nz
      have h := CurvePlaceProjection.value_of_mem (ratio_mem a ha v j)
      have hjn : a j ≠ 0 := by
        intro eq
        exact h.ne_zero nz (by rw [eq, zero_div])
      have order := h.ord_eq_zero nz
      rw [div_eq_mul_inv, v.ord_mul hjn (inv_ne_zero hn), v.ord_inv,
        ← sub_eq_add_neg, sub_eq_zero] at order
      exact first j hj ⟨hjn, fun i hi => order.le.trans (least i hi)⟩⟩

theorem ratio_value (v : Place L F) (i : Fin d) :
    v.HasValue (a i / a (leading a ha v)) ((ν a ha v).val i) :=
  CurvePlaceProjection.value_of_mem (ratio_mem a ha v i)

theorem homogeneous_value (v : Place L F) {p : MvPolynomial (Fin d) L} {m : ℕ}
    (hp : p.IsHomogeneous m) :
    v.HasValue ((a (leading a ha v))⁻¹ ^ m * aeval a p) (eval (ν a ha v).val p) := by
  rw [← GeomGenericIterate.aeval_smul hp a (a (leading a ha v))⁻¹]
  refine polynomial_value _ v _ ?_ p
  intro i
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  exact ratio_value a ha v i

theorem homogeneous_zero (v : Place L F) {p : MvPolynomial (Fin d) L} {m : ℕ}
    (hp : p.IsHomogeneous m) (vanish : aeval a p = 0) :
    eval (ν a ha v).val p = 0 := by
  have value := homogeneous_value a ha v hp
  rw [vanish, mul_zero] at value
  exact value.unique v.hasValue_zero

/-- A homogeneous equation which fails generically holds at only finitely many places. -/
theorem finite_zeros {p : MvPolynomial (Fin d) L} {m : ℕ}
    (hp : p.IsHomogeneous m) (nonzero : aeval a p ≠ 0) :
    {v : Place L F | eval (ν a ha v).val p = 0}.Finite := by
  have good : ∀ᶠ v : Place L F in cofinite, ∀ i, a i ≠ 0 →
      ¬ v.HasValue ((a i)⁻¹ ^ m * aeval a p) 0 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : a i = 0
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    filter_upwards [eventually_nonzero (L := L)
      (mul_ne_zero (pow_ne_zero m (inv_ne_zero hi)) nonzero)] with v hv
    exact fun _ => hv
  have small : {v : Place L F | ¬ ∀ i, a i ≠ 0 →
      ¬ v.HasValue ((a i)⁻¹ ^ m * aeval a p) 0}.Finite := good
  apply small.subset
  intro v hv regular
  have value := homogeneous_value a ha v hp
  change eval (ν a ha v).val p = 0 at hv
  rw [hv] at value
  exact regular _ (leading_spec a ha v).1.1 value

theorem coordinates (k : Fin d) (hk : a k = 1) (earlier : ∀ j < k, a j = 0)
    (i : Fin d) : ∀ᶠ v : Place L F in cofinite, v.HasValue (a i) ((ν a ha v).val i) := by
  have good : ∀ᶠ v : Place L F in cofinite, ∀ j, v.ord (a j) = 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : a j = 0
    · exact Eventually.of_forall fun v => by rw [hj, v.ord_zero]
    exact CurveRationalGraph.almost_unit hj
  filter_upwards [good] with v hv
  have first := leading_spec a ha v
  have selected : leading a ha v = k := by
    apply le_antisymm
    · apply le_of_not_gt
      intro h
      exact first.2 k h ⟨by rw [hk]; exact one_ne_zero, fun j _ => by rw [hv, hv]⟩
    · exact le_of_not_gt fun h => first.1.1 (earlier _ h)
  have value := ratio_value a ha v i
  rw [selected, hk, div_one] at value
  exact value

theorem represented (k : Fin d) (hk : a k = 1) (earlier : ∀ j < k, a j = 0)
    (gen : IntermediateField.adjoin L (Set.range a) = ⊤) (f : F) :
    CurveRationalGraph.Represented (ν a ha : Place L F → NormalPoint L d) f :=
  CurveRationalGraph.represented_of_coordinates _ a gen (coordinates a ha k hk earlier) f

/-- A single nonconstant coordinate suffices because one coordinate is identically one. -/
theorem finite_fiber_of_nonconstant (i : Fin d) (move : ∀ c : L, a i ≠ algebraMap L F c)
    (x : NormalPoint L d) : {v : Place L F | ν a ha v = x}.Finite := by
  obtain ⟨k, hk⟩ := ha
  by_cases hx : x.val k = 0
  · have nz : aeval a (X k : MvPolynomial (Fin d) L) ≠ 0 := by
      rw [aeval_X, hk]
      exact one_ne_zero
    apply (finite_zeros a ⟨k, hk⟩ (isHomogeneous_X L k) nz).subset
    intro v hv
    change ν a ⟨k, hk⟩ v = x at hv
    change eval (ν a ⟨k, hk⟩ v).val (X k) = 0
    rw [hv, eval_X, hx]
  · have nz : aeval a (X i - C (x.val i / x.val k) * X k) ≠ 0 := by
      rw [map_sub, map_mul, aeval_X, aeval_X, aeval_C, hk, mul_one]
      exact sub_ne_zero.mpr (move _)
    apply (finite_zeros a ⟨k, hk⟩
      ((isHomogeneous_X L i).sub (isHomogeneous_C_mul_X (x.val i / x.val k) k)) nz).subset
    intro v hv
    change ν a ⟨k, hk⟩ v = x at hv
    change eval (ν a ⟨k, hk⟩ v).val (X i - C (x.val i / x.val k) * X k) = 0
    rw [hv, map_sub, map_mul, eval_X, eval_X, eval_C, div_mul_cancel₀ _ hx, sub_self]

theorem finite_fiber (gen : IntermediateField.adjoin L (Set.range a) = ⊤)
    (x : NormalPoint L d) : {v : Place L F | ν a ha v = x}.Finite := by
  by_cases h : {v : Place L F | ν a ha v = x}.Nonempty
  · obtain ⟨v, _⟩ := h
    obtain ⟨i, hi⟩ := moving_coordinate a v gen
    exact finite_fiber_of_nonconstant a ha i hi x
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact Set.finite_empty

end Q476.CurvePlaceMap
