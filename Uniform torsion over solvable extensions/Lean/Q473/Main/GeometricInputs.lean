import Q473.Main.GeometricTheorems

import Q473.ModelBridge.BettiBasis
import Q473.ModelBridge.GroundAmbient
import Q473.ModelBridge.GroundFactors

noncomputable section
namespace Q473.Main
open AlgebraicGeometry CategoryTheory
open Q473.Variety Q473.ModelBridge
open Q473.DepthBridge Q473.PrimeBridge

/-- Geometric isogenies, independent of a Betti basis. -/
def IsogenyDecomposition : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
    ∀ P : PullbackModel A (geometricSpec K).hom, Nonempty (IsogenyFactors A P.variety)

/-- Betti comparison on each variety at a fixed complex embedding. The
matrix is specified by its action on all complex points of the torus. -/
def BettiRealization : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (P : PullbackModel A (geometricSpec K).hom) (s : IsogenyFactors A P.variety)
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2*A.dim) → Additive Circle)),
    (letI := A.analyticTopology ι
     Continuous e ∧ Continuous e.symm) →
    ∀ M : ↥(geometricEndRing A) → Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ,
    (∀ a : ↥(geometricEndRing A), ∀ u : GeometricEndFamily A,
      u.app (geometricSpec K) (𝟙 _) = a.val →
      ∀ x : A.ComplexPoints ι, ∀ i, e (u.complex ι x) i = ∑ j, M a i j • e x j) →
      ∃ H : RationalHomology (AlgebraicClosure K), Nonempty (BettiComparisonData P s H M)

theorem analytic_decomposition_of_isogenies
    (comparison : ComplexComparisonAll) (isogenies : IsogenyDecomposition)
    (bettiH : BettiRealization) (g d : ℕ) :
    AnalyticDecomposition comparison g d := by
  intro i
  obtain ⟨P⟩ := exists_pullback_model i.variety (geometricSpec i.K).hom
  obtain ⟨s⟩ := isogenies i.variety P
  let T := chosenTorus comparison i
  let ρ := chosenHomology comparison i
  obtain ⟨H, ⟨t⟩⟩ := bettiH i.variety P s T.embedding T.torus
    (chosenTorus_continuous comparison i)
    (fun a => matrixAction ρ T.basis a)
    (fun a u hu => analyticBettiTorus_complex i ((comparison i.K).1 i.variety) a u hu)
  exact poincare_of_betti_basis T.basis (homologyCoordinates T.rank) P s H ρ t

/-- The comparison and the auxiliary tori are needed only for number
fields and their algebraic closures. -/
def UniformAnalyticInput : Prop :=
  ComplexComparisonAll ∧
    ∀ {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ),
      Nonempty (GroundTori ι)

theorem betti_realization_of_uniform_analytic
    (analytic : UniformAnalyticInput) : BettiRealization := by
  intro K _ _ A P s ι e he M hM
  obtain ⟨T⟩ := analytic.2 ι
  obtain ⟨E, hE⟩ := ambient_of_ground_tori P T e he M hM
  choose F hF using fun b => factor_of_ground_tori T (s.X b)
  exact ⟨T.homology, ⟨⟨E, F, hE, hF⟩⟩⟩
end Q473.Main
