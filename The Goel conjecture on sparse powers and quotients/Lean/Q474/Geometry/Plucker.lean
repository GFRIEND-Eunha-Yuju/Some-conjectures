import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! Determinant coordinates of a logarithmic tangent space. -/

namespace Q474.Geometry

variable {K F κ ι : Type*} [Field K] [Field F] [Algebra K F]

private noncomputable def logEval (K : Type*) [Field K] [Algebra K F] (z : F) :
    Derivation K F F →ₗ[F] F where
  toFun T := T z / z
  map_add' T U := by rw [Derivation.add_apply, add_div]
  map_smul' b T := by
    simp only [Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc]

noncomputable def logPivot (x : κ → F) (D : ι → Derivation K F F) (j : ι → κ) :
    Matrix ι ι F := Matrix.of fun l m => D l (x (j m)) / x (j m)

variable [Fintype ι] [DecidableEq ι]

noncomputable def pluckerRatio (x : κ → F) (D : ι → Derivation K F F)
    (j : ι → κ) (m : ι) (i : κ) : F :=
  ((logPivot x D j).updateCol m fun l => D l (x i) / x i).det / (logPivot x D j).det

theorem pluckerRatio_pivot (x : κ → F) (D : ι → Derivation K F F)
    (j : ι → κ) (hdet : (logPivot x D j).det ≠ 0) (m l : ι) :
    pluckerRatio x D j m (j l) = if m = l then 1 else 0 := by
  let A := logPivot x D j
  change A.cramer (fun k => A k l) m / A.det = _
  rw [Matrix.cramer_row_self A _ l (fun _ => rfl), Pi.single_apply]
  by_cases h : m = l
  · subst m
    simp [div_self (show A.det ≠ 0 from hdet)]
  · simp [h]

/-- The rows of the normalized chart are logarithmic derivatives as well. -/
theorem pluckerRatio_rows (x : κ → F) (D : ι → Derivation K F F) (j : ι → κ) :
    ∃ D' : ι → Derivation K F F, ∀ m i, D' m (x i) / x i = pluckerRatio x D j m i := by
  let A := logPivot x D j
  refine ⟨fun m => A.det⁻¹ • ∑ l, A.adjugate m l • D l, ?_⟩
  intro m i
  change logEval K (x i) (A.det⁻¹ • ∑ l, A.adjugate m l • D l) =
    A.cramer (fun l => D l (x i) / x i) m / A.det
  rw [map_smul, map_sum, Matrix.cramer_eq_adjugate_mulVec, div_eq_mul_inv, mul_comm]
  simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct]
  rfl

private theorem pluckerRatio_row_expand (x : κ → F) (D : ι → Derivation K F F)
    (j : ι → κ) (hdet : (logPivot x D j).det ≠ 0) (l : ι) (i : κ) :
    D l (x i) / x i = ∑ m, pluckerRatio x D j m i * (D l (x (j m)) / x (j m)) := by
  let A := logPivot x D j
  let b := fun k => D k (x i) / x i
  have h := congrFun (Matrix.mulVec_cramer A b) l
  change (∑ m, A l m * A.cramer b m) = A.det * b l at h
  change b l = ∑ m, (A.cramer b m / A.det) * A l m
  calc
    b l = (∑ m, A l m * A.cramer b m) / A.det := by
      rw [h, mul_div_cancel_left₀ _ hdet]
    _ = _ := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [div_eq_mul_inv, mul_assoc, mul_comm]

/-- If the original rows span the derivations, every logarithmic tangent
vector is reconstructed from its entries in the pivot columns. -/
theorem pluckerRatio_expand (x : κ → F) (D : ι → Derivation K F F)
    (j : ι → κ) (hdet : (logPivot x D j).det ≠ 0)
    (hspan : Submodule.span F (Set.range D) = ⊤) (T : Derivation K F F) (i : κ) :
    T (x i) / x i = ∑ m, pluckerRatio x D j m i * (T (x (j m)) / x (j m)) := by
  have hT : T ∈ Submodule.span F (Set.range D) := by rw [hspan]; exact Submodule.mem_top
  induction hT using Submodule.span_induction with
  | mem U hU =>
    obtain ⟨l, rfl⟩ := hU
    exact pluckerRatio_row_expand x D j hdet l i
  | zero => simp
  | add U V _ _ hU hV =>
    simp only [Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib, hU, hV]
  | smul b U _ hU =>
    simp only [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, hU, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

end Q474.Geometry
