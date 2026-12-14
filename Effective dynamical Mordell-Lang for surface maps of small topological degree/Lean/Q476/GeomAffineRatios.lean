import Mathlib
import Q476.GeomProjection
import Q476.GeomClearVisible

/-! Changing the nonzero projective coordinate preserves the generated
field. Elements of this field are fractions of polynomial evaluations. -/

namespace Q476.GeomAffineRatios

open scoped Pointwise

variable {L E σ : Type*} [Field L] [Field E] [Algebra L E]

/-- The variables need not be finite or algebraically independent.
Only the family for which we clear denominators has to be finite. -/
theorem common_denominator {ι : Type*} [Finite ι] (r : σ → E) (x : ι → E)
    (hx : ∀ i, x i ∈ IntermediateField.adjoin L (Set.range r)) :
    ∃ u : E, u ≠ 0 ∧ u ∈ Algebra.adjoin L (Set.range r) ∧
      ∀ i, u * x i ∈ Algebra.adjoin L (Set.range r) := by
  let V := Submodule.span L (insert (1 : E) (Set.range r))
  let A := Algebra.adjoin L (Set.range r)
  have one : (1 : E) ∈ V := Submodule.subset_span (by simp)
  have first : (1 : E) ∈ V ^ (0 : ℕ) := by
    rw [pow_zero]
    exact Submodule.one_le.mp le_rfl
  have contained : V ≤ A.toSubmodule := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact A.one_mem
    · exact Algebra.subset_adjoin hz
  have powers (n : ℕ) : V ^ n ≤ A.toSubmodule := by
    induction n with
    | zero => rw [pow_zero]; exact Submodule.one_le.mpr A.one_mem
    | succ n ih =>
      rw [pow_succ]
      exact Submodule.mul_le.mpr fun _ hu _ hv => A.mul_mem (ih hu) (contained hv)
  have visible : IntermediateField.adjoin L (Set.range r) ≤ GeomProjection.functionField V := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    have hz' : z ∈ V := Submodule.subset_span (Set.mem_insert_iff.mpr (Or.inr hz))
    exact GeomClearVisible.mem_visible (fun n => V ^ n) 1 z (by simpa only [pow_one] using hz')
  obtain ⟨u, n, hu, hun, hux⟩ := GeomClearVisible.clear_family (fun n => V ^ n)
    (GeomProjection.pow_mono V one) first (GeomProjection.pow_mul V)
    (fun i : ι => ⟨x i, visible (hx i)⟩)
  exact ⟨u, hu, powers n hun, fun i => powers n (hux i)⟩

theorem exists_algebra_div (r : σ → E) {x : E}
    (hx : x ∈ IntermediateField.adjoin L (Set.range r)) :
    ∃ a b : Algebra.adjoin L (Set.range r), b.val ≠ 0 ∧ x = a.val / b.val := by
  obtain ⟨u, hu, huA, hux⟩ :=
    common_denominator (L := L) r (fun _ : Unit => x) (fun _ => hx)
  exact ⟨⟨u * x, hux ()⟩, ⟨u, huA⟩, hu, (eq_div_iff hu).mpr (mul_comm x u)⟩

theorem exists_aeval_div (r : σ → E) {x : E}
    (hx : x ∈ IntermediateField.adjoin L (Set.range r)) :
    ∃ p q : MvPolynomial σ L, MvPolynomial.aeval r q ≠ 0 ∧
      x = MvPolynomial.aeval r p / MvPolynomial.aeval r q := by
  obtain ⟨a, b, hb, hab⟩ := exists_algebra_div r hx
  have polynomial (z : E) (hz : z ∈ Algebra.adjoin L (Set.range r)) :
      ∃ p : MvPolynomial σ L, MvPolynomial.aeval r p = z := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hz
    exact hz
  obtain ⟨p, hp⟩ := polynomial a.val a.property
  obtain ⟨q, hq⟩ := polynomial b.val b.property
  exact ⟨p, q, by rwa [hq], by rw [hp, hq]; exact hab⟩

variable {d : ℕ}

/-- The old normalized coordinate gives the inverse of the new denominator. -/
theorem adjoin_ratios (f : Fin d → E) (j₀ : Fin d) (hf : f j₀ = 1)
    (generates : IntermediateField.adjoin L (Set.range f) = ⊤)
    (φ : E →ₐ[L] E) (j : Fin d) (hj : f j ≠ 0) :
    IntermediateField.adjoin L (Set.range fun i => φ (f i) / φ (f j)) = φ.fieldRange := by
  have mapped : IntermediateField.adjoin L (Set.range (φ ∘ f)) = φ.fieldRange := by
    rw [Set.range_comp, ← IntermediateField.adjoin_map, generates, AlgHom.fieldRange_eq_map]
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact φ.fieldRange.div_mem ⟨f i, rfl⟩ ⟨f j, rfl⟩
  · rw [← mapped]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    let F := IntermediateField.adjoin L (Set.range fun k => φ (f k) / φ (f j))
    have ratio (k : Fin d) : φ (f k) / φ (f j) ∈ F :=
      IntermediateField.subset_adjoin L _ ⟨k, rfl⟩
    have inv_mem : (φ (f j))⁻¹ ∈ F := by
      simpa only [hf, map_one, one_div] using ratio j₀
    have denom : φ (f j) ∈ F := by simpa only [inv_inv] using F.inv_mem inv_mem
    have nonzero : φ (f j) ≠ 0 := fun h => hj (φ.injective (h.trans φ.map_zero.symm))
    change φ (f i) ∈ F
    simpa only [div_mul_cancel₀ _ nonzero] using F.mul_mem (ratio i) denom

theorem fieldRange_fraction (f : Fin d → E) (j₀ : Fin d) (hf : f j₀ = 1)
    (generates : IntermediateField.adjoin L (Set.range f) = ⊤)
    (φ : E →ₐ[L] E) (j : Fin d) (hj : f j ≠ 0) (x : φ.fieldRange) :
    ∃ a b : Algebra.adjoin L (Set.range fun i => φ (f i) / φ (f j)),
      b.val ≠ 0 ∧ x.val = a.val / b.val := by
  apply exists_algebra_div (L := L) (fun i => φ (f i) / φ (f j))
  rw [adjoin_ratios f j₀ hf generates φ j hj]
  exact x.property

end Q476.GeomAffineRatios
