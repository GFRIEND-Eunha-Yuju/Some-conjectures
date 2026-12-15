import PositiveAlgebraicCover
import PositiveComplexNode
import PositiveChartFinite
import PositiveDescendTarget
import PositiveReducedCover
import PositiveSingleNode
import PositiveNodeScheme
import PositiveNodeInfinite
import PositiveTensorFinite
import PositiveBigTarget
import PositiveNoetherian
import PositiveEquivariantNode
import PositiveDenseFinite
import PositiveEmbeddingBase
import PositiveDensePatch
import PositiveTargetBase
import PositiveFiniteBase
import PositiveLiftBase
import PositiveArrowDominates
import PositiveNormalizedEnumerate
import PositiveRawTargets
import PositiveNormalizationMatrix
import PositiveEnumerateTargets
import PositiveSectionTest
import PositiveGeometricEnumerate
import PositiveGeometricTargets
import PositiveSectionEnumerate
import PositiveOpenEnumerate
import PositiveConnectedRule
import PositiveParameterProgress
import PositiveParameterEnumerate
import PositiveParameterSearch
import PositiveCertified
import PositiveGeoTest
import PositiveGaloisTestEff
import PositiveCoreEff
import PositiveBranchesEff
import PositiveBranches
import PositiveTerminal
import PositiveStartValid
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped TensorProduct
namespace Positive
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
variable {r : ℕ}
open CategoryTheory.Limits
open OAI.NumberTheory.Vojta.Geometry
def CoversComplex : Prop :=
  ∀ (Z : SchFT qbar) (ι : Z.X ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]
    [AlgebraicGeometry.IsReduced Z.X], ι ≫ scalarProjection U = Z.π →
    Set.Infinite {z : Sp qbar ⟶ Z.X | z ≫ Z.π = 𝟙 _} →
    (∀ x y, OrbitChart.Rel (D := D) x y → OnNode T ι y → OnNode T ι x) →
    ComplexNode (D := D) Z (ι ≫ chartProjection T)

theorem algebraic_of_complex [Algebra (𝓞 K) U] {m : ℕ}
    (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin m))
    (hc : CoversComplex T) : CoversAlgebraic T := by
  intro Z ι hι hred hi hs
  have := chart_lft T
  have := chart_qc T
  have := chart_qs T
  have hft : LocallyOfFiniteType (scalarProjection U) := by
    unfold scalarProjection
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (tensor_finite Q))
  have : IsSFT (ι ≫ scalarProjection U) := by exact {}
  let R : SchFT qbar := ⟨Z,ι ≫ scalarProjection U⟩
  have hr := hc R ι rfl hi hs
  obtain ⟨L,V,N,W,j,hj,q,hq,he,p,hp,O,hO,hsm,hpr,hgi,hw,g,hg,ho,hd,hb,hbase,ha⟩ :=
    specialize_complex (D := D) R (ι ≫ chartProjection T) hr
  have haff : IsAffine Z := isAffine_of_isAffineHom ι
  have hn : IsAffine N.X := isAffine_of_isAffineHom p.hom
  have hv : IsAffine V.X := isAffine_of_isAffineHom q.hom
  let a := (j ≫ q.hom ≫ p.hom) ≫ ι ≫ chartProjection T
  obtain ⟨h,hg',ha'⟩ := ha
  have ec : g ≫ W.π = (j ≫ q.hom ≫ p.hom ≫ ι) ≫ scalarProjection U := by
    rw [hbase]
    change (j ≫ q.hom ≫ p.hom) ≫ ι ≫ scalarProjection U = _
    simp only [Category.assoc]
  refine ⟨L,V.X,N.X,hv,hn,j,hj,q.hom,hq,he,p.hom,hp,O,hO,ho,W,hsm,hpr,hgi,hw,
    g,hg,a,h,hd,hb,ec,?_,ha',?_,hg'⟩
  · unfold a
    simp only [Category.assoc]
  · rw [← ec,← Category.assoc,hg',Category.assoc]

#print axioms algebraic_of_complex
end
end Positive

