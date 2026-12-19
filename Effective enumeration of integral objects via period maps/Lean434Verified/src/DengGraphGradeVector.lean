import DengGraphGradeScale
noncomputable section
open Module PiTensorProduct
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000
namespace Positive.Active.Deng.GradeDet
open Higgs.Plucker TensorBlocks GriffithsPower
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {M : Model V} {N : Model W} {Q B : Flag M} {R C : Flag N} {e : V ≃ₗ[ℂ] W}
    {p : ℤ} {d : ℤ → ℕ} {l : ℕ}

/-! # The graded tensor attached to the positive graph frame

The factor from each adapted basis is divided out. The result is a generator
in the actual Hodge grade, independent of all auxiliary graded bases for a
fixed ordering of the determinant factors. No holomorphic splitting is used.
-/

variable {s : Finset ℤ} {r : s → ℕ} (n : ℕ)

def gradedVector (g : Frames Q r) : Flat (sizeAt n (weight s) r) V :=
  multiAlt (r := sizeAt n (weight s) r) fun c j ↦ (g c.1 j : V)

omit [FiniteDimensional ℂ V] in
theorem gradedVector_ne (g : Frames Q r) : gradedVector n g ≠ 0 :=
  multiAlt_ne_zero (U := fun c : Copies n (weight s) ↦ Q.grade c.1.val)
    (r := sizeAt n (weight s) r) (fun c ↦ g c.1)

omit [FiniteDimensional ℂ V] in
theorem gradedVector_mem (hs : ∀ i : s, 0 ≤ i.val) (g : Frames Q r) :
    gradedVector n g ∈ TensorGrading.grade (Factors n (weight s) r) Q.grade (index n (weight s) r) := by
  rw [← index_eq]
  apply multiAlt_mem id Q.grade (fun c : Copies n (weight s) ↦ (weight s c.1 : ℤ))
    (r := sizeAt n (weight s) r) (fun c j ↦ (g c.1 j : V))
  intro c j
  rw [weight, Int.toNat_of_nonneg (hs c.1)]
  exact (g c.1 j).property

private theorem grade_columns (he : Carries e Q R) (iso : ∀ v w, N.h (e v) (e w) = M.h v w)
    (g : Basis (Fin l) ℂ (Q.grade p)) (g' : Basis (Fin l) ℂ (R.grade p)) (j : Fin l) :
    (∑ k, (LinearMap.toMatrix g g' (gradeEquiv he p).toLinearMap) k j • (g' k : W)) = e (g j) := by
  rw [← gradeEquiv_isometry he iso p (g j)]
  simpa only [LinearMap.toMatrix_apply', LinearEquiv.coe_coe, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    using congrArg (fun v : R.grade p ↦ (v : W)) (g'.sum_repr (gradeEquiv he p (g j)))

theorem gradedVector_transport (he : Carries e Q R) (iso : ∀ v w, N.h (e v) (e w) = M.h v w)
    (g : Frames Q r) (g' : Frames R r) :
    PiTensorProduct.map (fun _ ↦ e.toLinearMap) (gradedVector n g) =
      (∏ i : s, (LinearMap.toMatrix (g i) (g' i) (gradeEquiv he i.val).toLinearMap).det ^ weight s i) ^ n •
        gradedVector n g' := by
  unfold gradedVector
  rw [multiAlt_transport (r := sizeAt n (weight s) r) e.toLinearMap _
    (fun c j ↦ (g' c.1 j : W)) (fun c ↦ LinearMap.toMatrix (g c.1) (g' c.1)
      (gradeEquiv he c.1.val).toLinearMap) (fun c ↦ grade_columns he iso (g c.1) (g' c.1))]
  exact congrArg (· • _) (prod_copies n (weight s) (fun i ↦
    (LinearMap.toMatrix (g i) (g' i) (gradeEquiv he i.val).toLinearMap).det))

def corrected (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Frames Q r) (o : Orders d r) : Flat (sizeAt n (weight s) r) V :=
  (scale hb db g o)⁻¹ ^ n • gradedVector n g

theorem corrected_ne (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Frames Q r) (o : Orders d r) : corrected n hb db g o ≠ 0 :=
  smul_ne_zero (pow_ne_zero _ (inv_ne_zero (scale_ne _ _ _ _))) (gradedVector_ne _ _)

theorem corrected_mem (hs : ∀ i : s, 0 ≤ i.val) (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Frames Q r) (o : Orders d r) :
    corrected n hb db g o ∈ TensorGrading.grade (Factors n (weight s) r) Q.grade (index n (weight s) r) :=
  Submodule.smul_mem _ _ (gradedVector_mem n hs g)

private theorem character {a b c t : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : t * a = b * c) :
    a⁻¹ ^ n * c ^ n = t ^ n * b⁻¹ ^ n := by
  rw [← mul_pow, ← mul_pow]
  congr 1
  rw [mul_comm a⁻¹, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff ha hb, mul_comm c, ← h]

theorem corrected_transport (h : SameStepRanks B C) (he : Carries e Q R)
    (iso : ∀ v w, N.h (e v) (e w) = M.h v w)
    (hb : Q ∈ B.hood) (hc : R ∈ C.hood) (db : ∀ i, d i = stepRank B i)
    (dc : ∀ i, d i = stepRank C i) (g : Frames Q r) (g' : Frames R r) (o : Orders d r) :
    PiTensorProduct.map (fun _ ↦ e.toLinearMap) (corrected n hb db g o) =
      (∏ i ∈ s, ((markedChange e h Q i).det / (markedChange e h Q (i+1)).det) ^ i.toNat) ^ n •
        corrected n hc dc g' o := by
  rw [corrected, corrected, map_smul, gradedVector_transport n he iso g g', smul_smul, smul_smul,
    character n (scale_ne hb db g o) (scale_ne hc dc g' o) (scale_change h he hb hc db dc g g' o)]

private theorem self_det (hb : Q ∈ B.hood) (i : ℤ) :
    (markedChange (LinearEquiv.refl ℂ V) (B := B) (C := B) (fun _ ↦ rfl) Q i).det = 1 := by
  let h : SameStepRanks B B := fun _ ↦ rfl
  apply mul_left_cancel₀ (markedChange_det_ne h (Carries.refl Q) hb hb i)
  rw [mul_one]
  exact markedChange_det_cocycle h h h (Carries.refl Q) (Carries.refl Q) hb hb hb i

theorem corrected_independent (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g g' : Frames Q r) (o : Orders d r) : corrected n hb db g o = corrected n hb db g' o := by
  have ht := corrected_transport n (fun _ ↦ rfl) (Carries.refl Q) (fun _ _ ↦ rfl)
    hb hb db db g g' o
  simpa only [LinearEquiv.refl_toLinearMap, PiTensorProduct.map_id, LinearMap.id_apply,
    self_det hb, div_one, one_pow, Finset.prod_const_one, one_smul] using ht

/-- The image is exactly the tensor product of the top exterior powers of the
actual grades. The ordering affects the generator, not its span. -/
theorem range_corrected (hb : Q ∈ B.hood) (db : ∀ i, d i = stepRank B i)
    (g : Frames Q r) (o : Orders d r) :
    LinearMap.range (detInclusion (sizeAt n (weight s) r)
      (fun c : Copies n (weight s) ↦ Q.grade c.1.val)) = ℂ ∙ corrected n hb db g o := by
  rw [range_detInclusion (r := sizeAt n (weight s) r)
    (U := fun c : Copies n (weight s) ↦ Q.grade c.1.val) (fun c ↦ g c.1), corrected]
  apply le_antisymm <;> apply (Submodule.span_singleton_le_iff_mem _ _).mpr <;>
    apply Submodule.mem_span_singleton.mpr
  · exact ⟨_, inv_smul_smul₀ (pow_ne_zero n (inv_ne_zero (scale_ne hb db g o))) (gradedVector n g)⟩
  · exact ⟨_, rfl⟩

end Positive.Active.Deng.GradeDet
end
