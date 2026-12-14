import Q474.Decision.TraceBounds
import Mathlib.FieldTheory.PrimitiveElement

/-! Reconstruct a possible root from finitely many bounded integer traces. -/
namespace Q474.Decision.FieldCode

open Polynomial

variable {K : Type*} [Field K] [NumberField K]

noncomputable def generatorPowerBasis (a : K)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) : PowerBasis ℚ K :=
  (IntermediateField.adjoin.powerBasis (IsIntegral.of_finite ℚ a)).map
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)

noncomputable def generatorBasis (a : K)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) :
    Module.Basis (Fin (minpoly ℚ a).natDegree) ℚ K :=
  (generatorPowerBasis a hgen).basis

theorem generatorBasis_apply (a : K)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (i : Fin (minpoly ℚ a).natDegree) : generatorBasis a hgen i = a ^ i.val :=
  (generatorPowerBasis a hgen).basis_eq_pow i

noncomputable def traceDualPower (a : K)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) :
    Fin (minpoly ℚ a).natDegree → K :=
  (generatorBasis a hgen).traceDual

/-- The dual vectors can be calculated from the coefficients of the minimal
polynomial by synthetic division and one scalar division. -/
theorem traceDualPower_eq (a : K)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (i : Fin (minpoly ℚ a).natDegree) :
    traceDualPower a hgen i =
      (minpolyDiv ℚ a).coeff i.val / aeval a (derivative (minpoly ℚ a)) :=
  Module.Basis.traceDual_powerBasis_eq (generatorPowerBasis a hgen) i

theorem trace_reconstruct (a : K)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (x : K) (D : ℕ) (hD : 0 < D) (t : Fin (minpoly ℚ a).natDegree → ℤ)
    (ht : ∀ i, (t i : ℚ) = Algebra.trace ℚ K ((D : K) * x * a ^ i.val)) :
    x = (∑ i, (t i : K) * traceDualPower a hgen i) / (D : K) := by
  have hd : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  apply (eq_div_iff hd).mpr
  rw [mul_comm x (D : K)]
  refine ((generatorBasis a hgen).traceDual.sum_repr ((D : K) * x)).symm.trans ?_
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply,
    generatorBasis_apply, ← ht i, Algebra.smul_def]
  simp [traceDualPower]

/-- A finite search over this integer box is complete for every positive
exponent. The box and the dual basis are independent of the root. -/
theorem trace_root_box (a : K)
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (A Y D : ℕ) (hA : 1 ≤ A) (hY : 1 ≤ Y) (hD : 0 < D)
    (ha : IsIntegral ℤ a) (y : K) (hy : IsIntegral ℤ ((D : K) * y))
    (haB : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ (A : ℝ))
    (hyB : ∀ σ : K →+* ℂ, ‖σ y‖ ≤ (Y : ℝ))
    {x : K} {d : ℕ} (hd : 0 < d) (hxy : x ^ d = y) :
    ∃ t : Fin (minpoly ℚ a).natDegree → ℤ,
      (∀ i, (t i).natAbs ≤ (minpoly ℚ a).natDegree * D * Y * A ^ (minpoly ℚ a).natDegree) ∧
      x = (∑ i, (t i : K) * traceDualPower a hgen i) / (D : K) := by
  have hdim := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ a).mp hgen
  have h (i : Fin (minpoly ℚ a).natDegree) :=
    bounded_root_trace hd hxy A Y D hA hY ha hy haB hyB
      (minpoly ℚ a).natDegree i.val (Nat.le_of_lt i.isLt)
  refine ⟨fun i => (h i).choose, ?_, ?_⟩
  · intro i
    exact (h i).choose_spec.2.trans (by rw [← hdim])
  · exact trace_reconstruct a hgen x D hD _ (fun i => (h i).choose_spec.1)

end Q474.Decision.FieldCode
