import DengGradeGram
import DengGraphGradeVector

/-! # The positive Hodge metric of the graded Griffiths tensor

Read the actual fibre of a VHS flag in Hilbert coordinates, without changing
its ambient norm. On a single grade the polarization differs from the Hodge
pairing by one sign. On the tensor power we pull back the Hilbert metric,
not the projective seminorm. The unnormalized alternating sums contribute
one rank factorial per copy; the normalized sums give the determinant metric.
-/
noncomputable section
open Module PiTensorProduct OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.Deng.GradeDet
open Higgs.Plucker TensorBlocks GriffithsPower
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {M : Model V}
    {Q : Flag M} {p : ℤ}

private theorem norm_det_sg_smul {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ℤ) (A : Matrix ι ι ℂ) : ‖((sg p : ℂ) • A).det‖ = ‖A.det‖ := by
  have hs : ‖(sg p : ℂ)‖ = 1 := by rcases sg_eq p with h | h <;> simp [h]
  rw [Matrix.det_smul, norm_mul, norm_pow, hs, one_pow, one_mul]

/-- The sign changes the determinant by `sg p` raised to the dimension,
not its modulus. No assumption that `p` is in the support is needed. -/
theorem norm_det_gradeGram {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Basis ι ℂ (Q.grade p)) : ‖(gradeGram g).det‖ = ‖(hGram M g).det‖ :=
  norm_det_sg_smul p (hGram M g)

variable [FiniteDimensional ℂ V]

/-- Positive coordinates on the fibre; the original norm on `V` need not be Hodge. -/
def hodgeCoords (Q : Flag M) : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
  (exists_hodge_coordinates Q rfl).choose

@[simp] theorem norm_hodgeCoords (Q : Flag M) (v : V) : ‖hodgeCoords Q v‖ = hodgeNorm Q v :=
  (exists_hodge_coordinates Q rfl).choose_spec v

/-- The exact comparison holds for arbitrary columns, including dependent ones. -/
theorem gram_hodgeCoords_grade {ι : Type} (v : ι → Q.grade p) :
    Matrix.gram ℂ (fun j ↦ hodgeCoords Q (v j)) =
      (sg p : ℂ) • (Matrix.of fun j k ↦ M.h (v j) (v k)) := by
  ext j k
  exact SatSingular.GramPolar.inner_grade Q (hodgeCoords Q).toLinearMap (norm_hodgeCoords Q)
    (v j) (v k).property

theorem norm_det_gram_hodgeCoords_grade {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : ι → Q.grade p) :
    ‖(Matrix.gram ℂ (fun j ↦ hodgeCoords Q (v j))).det‖ =
      ‖(Matrix.of fun j k ↦ M.h (v j) (v k)).det‖ := by
  rw [gram_hodgeCoords_grade, norm_det_sg_smul]

theorem gradeGram_det_re_eq_norm_hGram {l : ℕ} (g : Basis (Fin l) ℂ (Q.grade p)) :
    (gradeGram g).det.re = ‖(hGram M g).det‖ := by
  rw [gradeGram_det_re_eq_norm, norm_det_gradeGram]

section Tensor
variable (Q : Flag M) (ι : Type*) [Fintype ι]

/-- Apply the Hodge coordinates in every slot, then take tensor coordinates. -/
def tensorHodgeCoords : PiTensorProduct ℂ (fun _ : ι ↦ V) ≃ₗ[ℂ]
    EuclideanSpace ℂ (ι → Fin (finrank ℂ V)) :=
  (PiTensorProduct.congr (fun _ : ι ↦ hodgeCoords Q)).trans
    (tensorRealization (fun _ : ι ↦ Fin (finrank ℂ V)))

variable [DecidableEq ι]

/-- A definite Hermitian form on the original algebraic tensor power. -/
@[instance_reducible] def tensorHodgeCore :
    InnerProductSpace.Core ℂ (PiTensorProduct ℂ (fun _ : ι ↦ V)) where
  inner x y := inner ℂ (tensorHodgeCoords Q ι x) (tensorHodgeCoords Q ι y)
  conj_inner_symm x y := inner_conj_symm (tensorHodgeCoords Q ι x) (tensorHodgeCoords Q ι y)
  re_inner_nonneg x := inner_self_nonneg
  add_left x y z := by simp only [map_add, inner_add_left]
  smul_left x y a := by simp only [map_smul, inner_smul_left]
  definite x hx := (tensorHodgeCoords Q ι).map_eq_zero_iff.mp (inner_self_eq_zero.mp hx)

variable {ι}

/-- The Hilbert length on the actual tensor power of `V`. -/
def tensorHodgeNorm (x : PiTensorProduct ℂ (fun _ : ι ↦ V)) : ℝ :=
  ‖tensorHodgeCoords Q ι x‖

theorem tensorHodgeNorm_eq (x : PiTensorProduct ℂ (fun _ : ι ↦ V)) :
    tensorHodgeNorm Q x = tensorHilbertNorm
      (PiTensorProduct.map (fun _ : ι ↦ (hodgeCoords Q).toLinearMap) x) := rfl

theorem tensorHodgeNorm_sq_eq_re_inner (x : PiTensorProduct ℂ (fun _ : ι ↦ V)) :
    tensorHodgeNorm Q x ^ 2 = ((tensorHodgeCore Q ι).inner x x).re := by
  rw [tensorHodgeNorm_eq, tensorHilbertNorm_sq_eq_re_inner]; rfl

@[simp] theorem tensorHodgeNorm_eq_zero_iff (x : PiTensorProduct ℂ (fun _ : ι ↦ V)) :
    tensorHodgeNorm Q x = 0 ↔ x = 0 := by
  rw [tensorHodgeNorm, norm_eq_zero, LinearEquiv.map_eq_zero_iff]

theorem tensorHodgeNorm_smul (a : ℂ) (x : PiTensorProduct ℂ (fun _ : ι ↦ V)) :
    tensorHodgeNorm Q (a • x) = ‖a‖ * tensorHodgeNorm Q x := by
  rw [tensorHodgeNorm, map_smul, norm_smul]; rfl

theorem tensorHodgeNorm_tprod (v : ι → V) :
    tensorHodgeNorm Q (tprod ℂ v) = ∏ i, hodgeNorm Q (v i) := by
  rw [tensorHodgeNorm_eq, PiTensorProduct.map_tprod, tensorHilbertNorm_tprod]
  exact Finset.prod_congr rfl fun i _ ↦ norm_hodgeCoords Q (v i)

private theorem inner_map_tprod {κ : Type} [Fintype κ]
    (T : V →ₗ[ℂ] EuclideanSpace ℂ κ) (hT : ∀ v, ‖T v‖ = hodgeNorm Q v) (v w : ι → V) :
    tensorHilbertInner (PiTensorProduct.map (fun _ : ι ↦ T) (tprod ℂ v))
      (PiTensorProduct.map (fun _ : ι ↦ T) (tprod ℂ w)) =
      ∏ i, ∑ p ∈ M.steps, (sg p : ℂ) * M.h (Q.Q p (v i)) (Q.Q p (w i)) := by
  rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, tensorHilbertInner_tprod]
  exact Finset.prod_congr rfl fun i _ ↦ SatSingular.GramPolar.inner_hodge Q T hT (v i) (w i)

theorem tensorHodgeCore_inner_tprod (v w : ι → V) :
    (tensorHodgeCore Q ι).inner (tprod ℂ v) (tprod ℂ w) =
      ∏ i, ∑ p ∈ M.steps, (sg p : ℂ) * M.h (Q.Q p (v i)) (Q.Q p (w i)) :=
  inner_map_tprod Q (hodgeCoords Q).toLinearMap (norm_hodgeCoords Q) v w

/-- Any Hilbert readout of the same fibre lengths gives the same pairing on
*all* tensors, not only on decomposable ones. -/
theorem tensorHodgeCore_inner_eq_map {κ : Type} [Fintype κ]
    (T : V →ₗ[ℂ] EuclideanSpace ℂ κ) (hT : ∀ v, ‖T v‖ = hodgeNorm Q v)
    (x y : PiTensorProduct ℂ (fun _ : ι ↦ V)) :
    (tensorHodgeCore Q ι).inner x y =
      tensorHilbertInner (PiTensorProduct.map (fun _ : ι ↦ T) x)
        (PiTensorProduct.map (fun _ : ι ↦ T) y) := by
  let L := (tensorRealization (fun _ : ι ↦ κ)).toLinearMap.comp
    (PiTensorProduct.map (fun _ : ι ↦ T))
  have pure (v w : ι → V) :
      inner ℂ (tensorHodgeCoords Q ι (tprod ℂ v)) (tensorHodgeCoords Q ι (tprod ℂ w)) =
        inner ℂ (L (tprod ℂ v)) (L (tprod ℂ w)) :=
    (tensorHodgeCore_inner_tprod Q v w).trans (inner_map_tprod Q T hT v w).symm
  change inner ℂ (tensorHodgeCoords Q ι x) (tensorHodgeCoords Q ι y) = inner ℂ (L x) (L y)
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, inner_add_left, hx, hy]
  | smul_tprod a v =>
    induction y using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, inner_add_right, hx, hy]
    | smul_tprod b w => simp only [map_smul, inner_smul_left, inner_smul_right, pure]

theorem tensorHodgeNorm_eq_map {κ : Type} [Fintype κ]
    (T : V →ₗ[ℂ] EuclideanSpace ℂ κ) (hT : ∀ v, ‖T v‖ = hodgeNorm Q v)
    (x : PiTensorProduct ℂ (fun _ : ι ↦ V)) :
    tensorHodgeNorm Q x = tensorHilbertNorm (PiTensorProduct.map (fun _ : ι ↦ T) x) := by
  refine (sq_eq_sq₀ (show 0 ≤ tensorHodgeNorm Q x from norm_nonneg _)
    (show 0 ≤ tensorHilbertNorm (PiTensorProduct.map (fun _ : ι ↦ T) x) from norm_nonneg _)).mp ?_
  rw [tensorHodgeNorm_sq_eq_re_inner, tensorHodgeCore_inner_eq_map Q T hT,
    tensorHilbertNorm_sq_eq_re_inner]

end Tensor

/-- Direct specialization of the weighted Griffiths formula to the actual
homogeneous pieces, for an arbitrary family of natural weights. -/
theorem tensorHodgeNorm_sq_normalizedVector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w r : ι → ℕ} (n : ℕ) (b : Frame w r Q.grade) :
    tensorHodgeNorm Q (normalizedVector n b) ^ 2 =
      (∏ i, ‖(hGram M (b i)).det‖ ^ w i) ^ n := by
  rw [tensorHodgeNorm_eq, norm_sq_map_normalizedVector]
  refine congrArg (· ^ n) (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [← gradeGram_eq_gram (b i) (hodgeCoords Q).toLinearMap (norm_hodgeCoords Q),
    gradeGram_det_re_eq_norm_hGram]

section Graded
variable {s : Finset ℤ} {r : s → ℕ} (n : ℕ)

/-- One signed sum divided by the square root of its rank factorial for each
of the `n * weight s i` copies of grade `i`. -/
def normalizedGradedVector (g : Frames Q r) : Flat (sizeAt n (weight s) r) V :=
  normalizedMultiAlt (r := sizeAt n (weight s) r) fun c j ↦ (g c.1 j : V)

omit [FiniteDimensional ℂ V] in
theorem normalizedGradedVector_eq_smul (g : Frames Q r) :
    normalizedGradedVector n g = blockScale (sizeAt n (weight s) r) • gradedVector n g :=
  normalizedMultiAlt_eq_smul _

omit [FiniteDimensional ℂ V] in
theorem normalizedGradedVector_ne (g : Frames Q r) : normalizedGradedVector n g ≠ 0 := by
  rw [normalizedGradedVector_eq_smul]
  exact smul_ne_zero (blockScale_ne_zero _) (gradedVector_ne _ _)

omit [FiniteDimensional ℂ V] in
theorem normalizedGradedVector_mem (hs : ∀ i : s, 0 ≤ i.val) (g : Frames Q r) :
    normalizedGradedVector n g ∈
      TensorGrading.grade (Factors n (weight s) r) Q.grade (index n (weight s) r) := by
  rw [normalizedGradedVector_eq_smul]
  exact Submodule.smul_mem _ _ (gradedVector_mem n hs g)

/-- The original alternating sums, with one factorial in each squared block length. -/
theorem tensorHodgeNorm_sq_gradedVector (g : Frames Q r) :
    tensorHodgeNorm Q (gradedVector n g) ^ 2 =
      (∏ i : s, (((r i).factorial : ℝ) * (gradeGram (g i)).det.re) ^ weight s i) ^ n := by
  rw [tensorHodgeNorm_eq, gradedVector, map_multiAlt, norm_sq_multiAlt, ← prod_copies]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [gradeGram_eq_gram (g c.1) (hodgeCoords Q).toLinearMap (norm_hodgeCoords Q)]
  rfl

/-- Normalizing gives the Griffiths determinant metric, with no factorial left. -/
theorem tensorHodgeNorm_sq_normalizedGradedVector (g : Frames Q r) :
    tensorHodgeNorm Q (normalizedGradedVector n g) ^ 2 =
      (∏ i : s, (gradeGram (g i)).det.re ^ weight s i) ^ n := by
  rw [tensorHodgeNorm_eq, normalizedGradedVector, map_normalizedMultiAlt,
    norm_sq_normalizedMultiAlt, ← prod_copies]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [gradeGram_eq_gram (g c.1) (hodgeCoords Q).toLinearMap (norm_hodgeCoords Q)]
  rfl

theorem tensorHodgeNorm_sq_gradedVector_eq_hGram (g : Frames Q r) :
    tensorHodgeNorm Q (gradedVector n g) ^ 2 =
      (∏ i : s, (((r i).factorial : ℝ) * ‖(hGram M (g i)).det‖) ^ weight s i) ^ n := by
  simp only [tensorHodgeNorm_sq_gradedVector, gradeGram_det_re_eq_norm_hGram]

theorem tensorHodgeNorm_sq_normalizedGradedVector_eq_hGram (g : Frames Q r) :
    tensorHodgeNorm Q (normalizedGradedVector n g) ^ 2 =
      (∏ i : s, ‖(hGram M (g i)).det‖ ^ weight s i) ^ n := by
  simp only [tensorHodgeNorm_sq_normalizedGradedVector, gradeGram_det_re_eq_norm_hGram]

/-- This also proves positivity when the set of labels is empty or a rank vanishes. -/
theorem weighted_hGram_pos (g : Frames Q r) :
    0 < (∏ i : s, ‖(hGram M (g i)).det‖ ^ weight s i) ^ n := by
  rw [← tensorHodgeNorm_sq_normalizedGradedVector_eq_hGram n g]
  exact sq_pos_of_ne_zero ((tensorHodgeNorm_eq_zero_iff Q _).not.mpr (normalizedGradedVector_ne n g))

end Graded

section PositiveLabels
variable {k : ℤ}
variable {r : ↥(Finset.Ioc 0 k) → ℕ} (n : ℕ)

/-- On the positive window the `toNat` in the multiplicity leaves each grade
unchanged. Only the submodule type is transported, not the ambient columns. -/
def iocFrame (g : Frames Q r) : Frame (weight (Finset.Ioc 0 k)) r Q.grade := fun i ↦
  (g i).map (LinearEquiv.ofEq _ _ (congrArg Q.grade
    (Int.toNat_of_nonneg (Finset.mem_Ioc.mp i.property).1.le).symm))

omit [FiniteDimensional ℂ V] in
theorem iocFrame_val (g : Frames Q r) (i : ↥(Finset.Ioc 0 k)) (j : Fin (r i)) :
    (iocFrame g i j : V) = (g i j : V) := by
  rw [iocFrame, Basis.map_apply]; rfl

omit [FiniteDimensional ℂ V] in
theorem vector_iocFrame (g : Frames Q r) : vector n (iocFrame g) = gradedVector n g := by
  simp only [vector, gradedVector, iocFrame_val]

omit [FiniteDimensional ℂ V] in
theorem normalizedVector_iocFrame (g : Frames Q r) :
    normalizedVector n (iocFrame g) = normalizedGradedVector n g := by
  rw [normalizedVector_eq_smul, vector_iocFrame, normalizedGradedVector_eq_smul]

omit [FiniteDimensional ℂ V] in
theorem normalizedGradedVector_mem_Ioc (g : Frames Q r) :
    normalizedGradedVector n g ∈
      TensorGrading.grade (Factors n (weight (Finset.Ioc 0 k)) r) Q.grade (index n (weight (Finset.Ioc 0 k)) r) := by
  rw [← normalizedVector_iocFrame]
  exact normalizedVector_mem _ _

/-- Unsquared Hodge length of the normalized positive-window generator. -/
theorem tensorHodgeNorm_normalizedGradedVector_Ioc (g : Frames Q r) :
    tensorHodgeNorm Q (normalizedGradedVector n g) =
      Real.sqrt ((∏ i : ↥(Finset.Ioc 0 k), ‖(hGram M (g i)).det‖ ^ i.val.toNat) ^ n) := by
  rw [← normalizedVector_iocFrame, ← Real.sqrt_sq (show 0 ≤ tensorHodgeNorm Q
    (normalizedVector n (iocFrame g)) from norm_nonneg _), tensorHodgeNorm_sq_normalizedVector]
  simp only [hGram, iocFrame_val, weight]

end PositiveLabels
end Positive.Active.Deng.GradeDet
end
