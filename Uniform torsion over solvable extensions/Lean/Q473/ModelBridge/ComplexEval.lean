import Q473.ModelBridge.GroundToriBase

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge

variable {K : Type} [Field K] {A : AbelianVariety K}
  (P : PullbackModel A (geometricSpec K).hom)
  (ι : AlgebraicClosure K →+* ℂ)

abbrev complexEval :
    GroundComplexPoints ι P.variety ≃+ A.ComplexPoints ι :=
  P.eval (groundComplexSpec ι)

theorem complexEval_continuous :
    letI := groundTopology ι P.variety
    letI := A.analyticTopology ι
    Continuous (complexEval P ι) ∧ Continuous (complexEval P ι).symm := by
  let := groundTopology ι P.variety
  let := A.analyticTopology ι
  constructor
  · apply continuous_def.mpr
    intro U hU T x
    let S : AffineTest K := ⟨T.R, T.p, T.ft⟩
    have eq : complexEval P ι ∘ T.evaluate ι x =
        S.evaluate ι (P.eval T.test x) := by
      funext t
      exact P.natural (T.atPoint ι t) x
    rw [← Set.preimage_comp, eq]
    exact hU S _
  · apply continuous_def.mpr
    intro U hU S x
    let T : GroundTest (AlgebraicClosure K) := ⟨S.R, S.p, S.ft⟩
    have eq : (complexEval P ι).symm ∘ S.evaluate ι x =
        T.evaluate ι ((P.eval T.test).symm x) := by
      funext t
      apply (complexEval P ι).injective
      rw [Function.comp_apply, AddEquiv.apply_symm_apply]
      have h := P.natural (T.atPoint ι t) ((P.eval T.test).symm x)
      rw [AddEquiv.apply_symm_apply] at h
      exact h.symm
    rw [← Set.preimage_comp, eq]
    exact hU T _

theorem complexEval_lift (u : GeometricEndFamily A) (x : GroundComplexPoints ι P.variety) :
    complexEval P ι ((liftGeometric P u).app (groundComplexSpec ι) x) =
      u.complex ι (complexEval P ι x) := by
  exact (complexEval P ι).apply_symm_apply _

end Q473.ModelBridge
