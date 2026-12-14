import Q473.ModelBridge.ComplexEval
import Q473.ModelBridge.TorusConjugacy
import Q473.ModelBridge.GroundTori

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge

variable {K : Type} [Field K] {A : AbelianVariety K}
  (P : PullbackModel A (geometricSpec K).hom)
  {ι : AlgebraicClosure K →+* ℂ}

theorem ambient_of_ground_tori
    (T : GroundTori ι) (e : A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle))
    (he : letI := A.analyticTopology ι
          Continuous e ∧ Continuous e.symm)
    (M : ↥(geometricEndRing A) → Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ)
    (hM : ∀ a : ↥(geometricEndRing A), ∀ u : GeometricEndFamily A,
      u.app (geometricSpec K) (𝟙 _) = a.val →
      ∀ x : A.ComplexPoints ι, ∀ i, e (u.complex ι x) i = ∑ j, M a i j • e x j) :
    ∃ E : T.homology.H P.variety ≃ₗ[ℚ] (Fin (2*A.dim) → ℚ),
      ∀ a : ↥(geometricEndRing A), ∀ f : GeometricEndFamily A,
      f.app (geometricSpec K) (𝟙 _) = a.val → ∀ x,
      E (T.homology.map (liftGeometric P f) x) =
        Matrix.toLin' ((M a).map (fun z => (z : ℚ))) (E x) := by
  let := groundTopology ι P.variety
  let := A.analyticTopology ι
  let F := (T.torus P.variety).symm.trans ((complexEval P ι).trans e)
  have cf : Continuous F :=
    he.1.comp ((complexEval_continuous P ι).1.comp (T.continuous P.variety).2)
  have ci : Continuous F.symm :=
    (T.continuous P.variety).1.comp ((complexEval_continuous P ι).2.comp he.2)
  obtain ⟨R, hr⟩ := torus_equiv_intertwining F cf ci
  refine ⟨R, fun a f hf => hr (T.matrix (liftGeometric P f)) (M a) ?_⟩
  intro x i
  obtain ⟨y, rfl⟩ := (T.torus P.variety).surjective x
  have act : (fun k => ∑ j, T.matrix (liftGeometric P f) k j • T.torus P.variety y j) =
      T.torus P.variety ((liftGeometric P f).app (groundComplexSpec ι) y) :=
    funext fun k => (T.matrix_apply (liftGeometric P f) y k).symm
  rw [act]
  simp only [F, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, complexEval_lift]
  exact hM a f hf _ i

end Q473.ModelBridge
