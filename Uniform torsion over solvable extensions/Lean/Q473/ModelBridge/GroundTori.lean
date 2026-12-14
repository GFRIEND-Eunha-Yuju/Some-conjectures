import Q473.ModelBridge.GroundToriBase
import Q473.ModelBridge.GroundToriMatrix

/-! The integral matrices acting on all complex points in the prescribed tori. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.ModelBridge.GroundTori
open Q473.Variety Q473.DepthBridge

variable {L : Type} [Field L] {ι : L →+* ℂ} (T : GroundTori ι)
  {X Y Z : AbelianVariety L}

private theorem matrix_exists (f : GroundMap X Y) :
    ∃ M : Matrix (Fin (2 * Y.dim)) (Fin (2 * X.dim)) ℤ,
      ∀ (x : GroundComplexPoints ι X) a, T.torus Y (f.app (groundComplexSpec ι) x) a =
        ∑ b, M a b • T.torus X x b := by
  letI := groundTopology ι X
  letI := groundTopology ι Y
  let F := (T.torus Y).toAddMonoidHom.comp
    ((f.app (groundComplexSpec ι)).comp (T.torus X).symm.toAddMonoidHom)
  have hF : Continuous F :=
    (T.continuous Y).1.comp ((groundMap_continuous ι f).comp (T.continuous X).2)
  obtain ⟨M, hm⟩ := continuous_torus_matrix_rect F hF
  refine ⟨M, fun x a => ?_⟩
  have h : F (T.torus X x) = T.torus Y (f.app (groundComplexSpec ι) x) := by
    change T.torus Y (f.app _ ((T.torus X).symm (T.torus X x))) = _
    rw [AddEquiv.symm_apply_apply]
  exact (congrFun h.symm a).trans (hm (T.torus X x) a)

def matrix (f : GroundMap X Y) : Matrix (Fin (2 * Y.dim)) (Fin (2 * X.dim)) ℤ :=
  (T.matrix_exists f).choose

theorem matrix_apply (f : GroundMap X Y) (x : GroundComplexPoints ι X)
    (a : Fin (2 * Y.dim)) :
    T.torus Y (f.app (groundComplexSpec ι) x) a = ∑ b, T.matrix f a b • T.torus X x b :=
  (T.matrix_exists f).choose_spec x a

theorem matrix_unique (f : GroundMap X Y)
    (M : Matrix (Fin (2 * Y.dim)) (Fin (2 * X.dim)) ℤ)
    (hM : ∀ (x : GroundComplexPoints ι X) a, T.torus Y (f.app (groundComplexSpec ι) x) a =
      ∑ b, M a b • T.torus X x b) :
    T.matrix f = M := by
  apply torus_matrix_ext_rect
  intro v a
  obtain ⟨x, rfl⟩ := (T.torus X).surjective v
  exact (T.matrix_apply f x a).symm.trans (hM x a)

theorem matrix_comp (g : GroundMap Y Z) (f : GroundMap X Y) :
    T.matrix (g.comp f) = T.matrix g * T.matrix f := by
  apply T.matrix_unique
  intro x a
  change T.torus Z (g.app (groundComplexSpec ι) (f.app (groundComplexSpec ι) x)) a = _
  rw [T.matrix_apply, integral_matrix_sum_mul_rect]
  exact Finset.sum_congr rfl fun b _ =>
    congrArg (fun y => T.matrix g a b • y) (T.matrix_apply f x b)

theorem matrix_sum {I : Type} [Fintype I] (f : I → GroundMap X Y) :
    T.matrix (groundSum f) = ∑ i, T.matrix (f i) := by
  apply T.matrix_unique
  intro x a
  change T.torus Y (∑ i, (f i).app (groundComplexSpec ι) x) a = _
  simp only [map_sum, Finset.sum_apply, T.matrix_apply, Matrix.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem matrix_zero (X Y : AbelianVariety L) : T.matrix (groundZero X Y) = 0 := by
  apply T.matrix_unique
  intro x a
  change T.torus Y 0 a = _
  simp

theorem matrix_times (X : AbelianVariety L) (n : ℕ) :
    T.matrix (GroundMap.times X n) = Matrix.diagonal (fun _ => (n : ℤ)) := by
  apply T.matrix_unique
  intro x a
  change T.torus X (n • x) a = _
  simp [Matrix.diagonal_apply, ite_smul]

def homology : RationalHomology L where
  H X := Fin (2 * X.dim) → ℚ
  map f := Matrix.toLin' ((T.matrix f).map (fun z => (z : ℚ)))
  comp g f x := by
    have heq : ((T.matrix g * T.matrix f).map (fun z => (z : ℚ))) =
        (T.matrix g).map (fun z => (z : ℚ)) * (T.matrix f).map (fun z => (z : ℚ)) := by
      ext
      simp only [Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    rw [T.matrix_comp, heq, Matrix.toLin'_mul]
    rfl
  sum f x := by
    rw [T.matrix_sum]
    funext a
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Matrix.sum_apply, Int.cast_sum, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_comm
  zero X Y x := by
    rw [T.matrix_zero]
    funext a
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  times X n x := by
    rw [T.matrix_times]
    funext a
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

theorem homology_map (f : GroundMap X Y) :
    T.homology.map f = Matrix.toLin' ((T.matrix f).map (fun z => (z : ℚ))) := rfl

end Q473.ModelBridge.GroundTori
