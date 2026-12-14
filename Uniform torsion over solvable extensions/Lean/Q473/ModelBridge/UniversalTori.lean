import Q473.ModelBridge.ComplexEval
import Q473.Main.SolvableExtensions

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge Q473.Main

/-- Topological uniformisation of an abelian variety over an embedded
algebraic closure of the rationals. No compatible choices are required. -/
def GeometricUniformisation : Prop :=
  ∀ {L : Type} [Field L] [CharZero L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    (ι : L →+* ℂ) (X : AbelianVariety L),
    ∃ e : GroundComplexPoints ι X ≃+ (Fin (2 * X.dim) → Additive Circle),
      letI := groundTopology ι X
      Continuous e ∧ Continuous e.symm

theorem GeometricUniformisation.tori (h : GeometricUniformisation)
    {L : Type} [Field L] [CharZero L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    (ι : L →+* ℂ) : Nonempty (GroundTori ι) := by
  choose e he using h ι
  exact ⟨e, he⟩

theorem analytic_of_pullback {K : Type} [Field K] (A : AbelianVariety K)
    (P : PullbackModel A (geometricSpec K).hom) (hd : P.variety.dim = A.dim)
    (ι : AlgebraicClosure K →+* ℂ) (T : GroundTori ι) : AnalyticUniformisation A := by
  have h : ∃ e : GroundComplexPoints ι P.variety ≃+ (Fin (2 * A.dim) → Additive Circle),
      letI := groundTopology ι P.variety
      Continuous e ∧ Continuous e.symm := by
    rw [← hd]
    exact ⟨T.torus P.variety, T.continuous P.variety⟩
  obtain ⟨e, he, hinv⟩ := h
  letI := groundTopology ι P.variety
  letI := A.analyticTopology ι
  obtain ⟨hf, hg⟩ := complexEval_continuous P ι
  exact ⟨ι, (complexEval P ι).symm.trans e, he.comp hg, hf.comp hinv⟩

theorem GeometricUniformisation.analytic (h : GeometricUniformisation)
    {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (A : AbelianVariety K) (P : PullbackModel A (geometricSpec K).hom)
    (hd : P.variety.dim = A.dim) : AnalyticUniformisation A := by
  letI : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  let ι : AlgebraicClosure K →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨T⟩ := h.tori ι
  exact analytic_of_pullback A P hd ι T

end Q473.ModelBridge
