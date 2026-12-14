import Q473.ModelBridge.GeometricBlocks
import Q473.Division.SplittingChange
import Q473.Division.IsogenyClosedPoints

/-! A simple summand of a pullback model as a geometric factor of the original variety. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge Q473.ModelBridge
namespace Q473.Division

variable {K : Type} [Field K] {A : AbelianVariety K}
    (P : PullbackModel A (geometricSpec K).hom) (B : AbelianVariety (AlgebraicClosure K))

/-- Evaluating the inclusion on the universal section gives a morphism to
the original variety. Naturality identifies its effect on geometric points. -/
theorem includedFactor_represented (f : GroundMap B P.variety) :
    RepresentedHom B A (geometricSpec K).hom
      ((SplittingChange.sections P (𝟙 (geometricSpec K))).toAddMonoidHom.comp
        (f.app (CMBasePoint _))) := by
  let u : (Over.map (geometricSpec K).hom).obj B.obj ⟶ A.obj :=
    P.eval B.obj (isogenyMap f)
  refine ⟨u.left, u.w, ?_⟩
  intro x
  let t : CMBasePoint (AlgebraicClosure K) ⟶ B.obj := x
  have hx : f.app (CMBasePoint _) x = P.variety.restrict t (isogenyMap f) :=
    isogenyMap_app f _ x
  have he : SplittingChange.sections P (𝟙 (geometricSpec K)) (f.app (CMBasePoint _) x) =
      A.restrict (SplittingChange.baseIso (𝟙 (geometricSpec K))).hom
        (A.restrict ((Over.map (geometricSpec K).hom).map t) (P.eval B.obj (isogenyMap f))) := by
    rw [hx]
    exact congrArg (A.restrict (SplittingChange.baseIso (𝟙 (geometricSpec K))).hom)
      (P.natural t (isogenyMap f))
  exact (congrArg (fun y : geometricSpec K ⟶ A.obj => y.left) he).trans
    (Category.id_comp (t.left ≫ u.left))

variable (h : SimpleOverClosure B) (f : GroundMap B P.variety)
    (hf : f.app (CMBasePoint _) ≠ 0)

def includedFactor : GeometricSimpleFactor A where
  B := B
  simple := h
  f := (SplittingChange.sections P (𝟙 (geometricSpec K))).toAddMonoidHom.comp
    (f.app (CMBasePoint _))
  rep := includedFactor_represented P B f
  nonzero := by
    intro hz
    apply hf
    apply AddMonoidHom.ext
    intro x
    apply (SplittingChange.sections P (𝟙 (geometricSpec K))).injective
    exact (DFunLike.congr_fun hz x).trans
      (map_zero (SplittingChange.sections P (𝟙 (geometricSpec K)))).symm

@[simp] theorem includedFactor_B : (includedFactor P B h f hf).B = B := rfl

end Q473.Division
