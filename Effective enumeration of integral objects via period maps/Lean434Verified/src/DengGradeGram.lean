import DengGraphGradeScale
import DengGramQuotient

/-! # Polarized Gram determinants of adjacent steps of the actual flag

The splitting uses `grade p` first, then `fil (p+1)`. The ambient Hermitian
form is not assumed positive on a filtration step. Only on the grade do we
insert `sg p` to obtain the positive Gram matrix. A graph basis need not be
adapted: its comparison with the split basis contributes the square of the
modulus of `frameFactor`, on the *lower* graph determinant.
-/
noncomputable section
open Module OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active.Deng.GradeDet
open Higgs.Plucker
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Model V} {Q B : Flag M} {p : ℤ} {ι κ : Type}

/-- Gram for the ambient polarization, with arbitrary basis indices so that no
ordering has to be chosen on a direct sum. -/
def hGram (M : Model V) {U : Submodule ℂ V} (a : Basis ι ℂ U) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ M.h (a i) (a j)

theorem hGram_step {n : ℕ} (a : Basis (Fin n) ℂ (Q.fil p)) :
    hGram M a = VolumeBound.gram a := rfl

/-- The positive Hodge Gram matrix on the homogeneous piece. -/
def gradeGram (g : Basis ι ℂ (Q.grade p)) : Matrix ι ι ℂ :=
  (sg p : ℂ) • hGram M g

theorem gradeGram_apply (g : Basis ι ℂ (Q.grade p)) (i j : ι) :
    gradeGram g i j = (sg p : ℂ) * M.h (g i) (g j) := rfl

theorem hGram_grade (g : Basis ι ℂ (Q.grade p)) :
    hGram M g = (sg p : ℂ) • gradeGram g := by
  rw [gradeGram, smul_smul, ← Complex.ofReal_mul, sg_mul_self, Complex.ofReal_one, one_smul]

/-- Polarization is conjugate-linear in the first slot; columns of the change
matrix are the coordinates of the new basis in the old one. -/
theorem hGram_change [Fintype ι] (M : Model V) {U : Submodule ℂ V} (a b : Basis ι ℂ U) :
    hGram M b = (a.toMatrix b).conjTranspose * hGram M a * a.toMatrix b := by
  have expand (j : ι) : ∑ i, a.toMatrix b i j • (a i : V) = (b j : V) := by
    simpa only [Basis.toMatrix_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      using congrArg (fun v : U ↦ (v : V)) (a.sum_repr (b j))
  have left (i j : ι) : ((a.toMatrix b).conjTranspose * hGram M a) i j =
      M.h (b i) (a j) := by
    rw [Matrix.mul_apply, ← expand i]
    simp [hGram, Matrix.conjTranspose_apply]
  ext i j
  rw [Matrix.mul_apply]
  change M.h (b i) (b j) = ∑ k, ((a.toMatrix b).conjTranspose * hGram M a) i k * a.toMatrix b k j
  rw [← expand j]
  simp only [left, map_sum, map_smul, smul_eq_mul, mul_comm]

variable [FiniteDimensional ℂ V]

section Split
variable (g : Basis ι ℂ (Q.grade p)) (u : Basis κ ℂ (Q.fil (p+1)))

/-- Both mixed blocks vanish by the actual orthogonal-complement condition in
`Flag.grade`, not by orthonormality of either chosen basis. -/
theorem split_gram : hGram M (splitBasis g u) =
    Matrix.fromBlocks (hGram M g) 0 0 (hGram M u) := by
  have hz (i : κ) (j : ι) : M.h (u i) (g j) = 0 := by
    rw [← Q.h_Q' (u i) (g j).property, Flag.Q, sub_apply,
      Q.P_eq (Q.pos.anti (show p ≤ p+1 by omega) (u i).property), Q.P_eq (u i).property,
      sub_self, map_zero, LinearMap.zero_apply]
  ext (i|i) (j|j) <;>
    simp only [hGram, Matrix.of_apply, splitBasis_inl, splitBasis_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, hz, fun k l ↦ M.symm.eq_iff.mp (hz k l)]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem det_split_gram : (hGram M (splitBasis g u)).det =
    (hGram M g).det * (hGram M u).det := by
  rw [split_gram, Matrix.det_fromBlocks_zero₁₂]

theorem det_split_gram_signed : (hGram M (splitBasis g u)).det =
    (sg p : ℂ) ^ Fintype.card ι * (gradeGram g).det * (hGram M u).det := by
  rw [det_split_gram, hGram_grade g, Matrix.det_smul]

/-- Taking absolute values removes exactly the parity factor, including for
empty blocks and indices outside the support. -/
theorem norm_det_split_gram : ‖(hGram M (splitBasis g u)).det‖ =
    ‖(gradeGram g).det‖ * ‖(hGram M u).det‖ := by
  have hs : ‖(sg p : ℂ)‖ = 1 := by rcases sg_eq p with h|h <;> simp [h]
  rw [det_split_gram_signed, norm_mul, norm_mul, norm_pow, hs, one_pow, one_mul]

end Split

section Graph
variable (hb : Q ∈ B.hood)

theorem hGram_graphBasis (p : ℤ) (f : ι ≃ Fin (stepRank B p)) :
    hGram M (graphBasis hb p f) = (graphGram B Q p).submatrix f f := by
  ext i j
  simp only [hGram, Matrix.of_apply, graphBasis_apply, Matrix.submatrix_apply, graphGram]

variable [Fintype ι] [DecidableEq ι]

theorem det_hGram_graphBasis (p : ℤ) (f : ι ≃ Fin (stepRank B p)) :
    (hGram M (graphBasis hb p f)).det = (graphGram B Q p).det := by
  rw [hGram_graphBasis, Matrix.det_submatrix_equiv_self]

/-- The exact, complex determinant identity in the convention of `frameFactor`.
There is no permutation sign: we reindex rows and columns together. -/
theorem det_hGram_frameFactor (a : Basis ι ℂ (Q.fil p)) (f : ι ≃ Fin (stepRank B p)) :
    (hGram M a).det = (‖frameFactor hb a f‖ : ℂ) ^ 2 * (graphGram B Q p).det := by
  rw [hGram_change M (graphBasis hb p f) a, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose, Complex.star_def, det_hGram_graphBasis,
    frameFactor, Basis.det_apply, ← Complex.conj_mul', mul_right_comm]

end Graph

/-- A Hilbert realization of the Hodge length reads precisely the signed
Gram matrix. It need not be a holomorphic or a preferred realization. -/
theorem gradeGram_eq_gram {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (g : Basis ι ℂ (Q.grade p)) (T : V →ₗ[ℂ] W) (hn : ∀ v, ‖T v‖ = hodgeNorm Q v) :
    gradeGram g = Matrix.gram ℂ (fun j ↦ T (g j)) := by
  ext i j
  exact (SatSingular.GramPolar.inner_grade Q T hn (g i) (g j).property).symm

variable {l : ℕ}

theorem gradeGram_det_re_eq_norm (g : Basis (Fin l) ℂ (Q.grade p)) :
    (gradeGram g).det.re = ‖(gradeGram g).det‖ := by
  obtain ⟨T,hn⟩ := exists_hodge_coordinates Q rfl
  rw [gradeGram_eq_gram g T.toLinearMap hn, TensorBlocks.gram_det_re_eq_norm]

section Scale
variable {d : ℤ → ℕ} (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Basis (Fin l) ℂ (Q.grade p)) (o : OrderAt p d l)

/-- One adjacent step, before dropping the phase of the polarization. -/
theorem scaleAt_det :
    (‖scaleAt hb db g o‖ : ℂ) ^ 2 * (graphGram B Q p).det =
      (sg p : ℂ) ^ l * (gradeGram g).det * (graphGram B Q (p+1)).det := by
  rw [scaleAt, ← det_hGram_frameFactor, adapted, det_split_gram_signed,
    Fintype.card_fin, det_hGram_graphBasis]

/-- Division-free version with all three positive squared lengths. -/
theorem scaleAt_norm :
    ‖scaleAt hb db g o‖ ^ 2 * ‖(graphGram B Q p).det‖ =
      ‖(gradeGram g).det‖ * ‖(graphGram B Q (p+1)).det‖ := by
  have hs : ‖(sg p : ℂ)‖ = 1 := by rcases sg_eq p with h|h <;> simp [h]
  have h := congrArg norm (scaleAt_det hb db g o)
  simpa only [norm_mul, norm_pow, Complex.norm_of_nonneg (norm_nonneg _), hs, one_pow, one_mul]
    using h

/-- Metric of the graded basis in the quotient of the two graph frames. -/
theorem gradeGram_det_scaleAt :
    (gradeGram g).det.re = ‖scaleAt hb db g o‖ ^ 2 *
      (‖(graphGram B Q p).det‖ / ‖(graphGram B Q (p+1)).det‖) := by
  rw [gradeGram_det_re_eq_norm, ← mul_div_assoc,
    eq_div_iff (norm_ne_zero_iff.mpr (graphGram_det_ne hb (p+1)))]
  exact (scaleAt_norm hb db g o).symm

/-- Direct input for the Hilbert Gram factors in `norm_sq_map_normalizedVector`. -/
theorem gram_det_scaleAt {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (T : V →ₗ[ℂ] W) (hn : ∀ v, ‖T v‖ = hodgeNorm Q v) :
    (Matrix.gram ℂ (fun j ↦ T (g j))).det.re = ‖scaleAt hb db g o‖ ^ 2 *
      (‖(graphGram B Q p).det‖ / ‖(graphGram B Q (p+1)).det‖) := by
  rw [← gradeGram_eq_gram g T hn, gradeGram_det_scaleAt hb db g o]

end Scale

/-- Strict positivity is intrinsic, also for the empty basis. -/
theorem gradeGram_det_pos (g : Basis (Fin l) ℂ (Q.grade p)) : 0 < (gradeGram g).det.re := by
  let db : ∀ i, stepRank Q i = stepRank Q i := fun _ ↦ rfl
  rw [gradeGram_det_scaleAt Q.mem_hood db g (ordering Q.mem_hood db g)]
  exact mul_pos (pow_pos (norm_pos_iff.mpr (scaleAt_ne _ _ _ _)) _) (div_pos
    (norm_pos_iff.mpr (graphGram_det_ne Q.mem_hood p))
    (norm_pos_iff.mpr (graphGram_det_ne Q.mem_hood (p+1))))

#print axioms split_gram
#print axioms det_split_gram_signed
#print axioms norm_det_split_gram
#print axioms det_hGram_frameFactor
#print axioms gradeGram_eq_gram
#print axioms scaleAt_det
#print axioms scaleAt_norm
#print axioms gradeGram_det_scaleAt
#print axioms gram_det_scaleAt
#print axioms gradeGram_det_pos
end Positive.Active.Deng.GradeDet
end
