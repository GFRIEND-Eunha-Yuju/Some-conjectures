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
def AlgebraicCover {Z : Scheme.{0}} (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) : Prop :=
  ∃ 
    (X V N : Scheme.{0}) (_ : IsAffine V) (_ : IsAffine N)
    (j : X ⟶ V) (_ : IsOpenImmersion j)
    (q : V ⟶ N) (_ : IsFinite q) (_ : Etale q)
    (p : N ⟶ Z) (_ : IsFinite p) (O : Z.Opens) (_ : IsIso (p ∣_ O)),
    Set.range (j ≫ q ≫ p) ⊆ (O : Set Z) ∧
    ∃ (W : SchFT qbar) (_ : Smooth W.π) (_ : IsProjective W.π)
      (_ : GeometricallyIrreducible W.π) (_ : IsIntegral W.X) (g : X ⟶ W.X) (_ : IsDominant g) (a : X ⟶ D.U) (h : pullback D.t a ⟶ X),
      0 < topologicalKrullDim W.X ∧ Big (canonical W.π) ∧
      g ≫ W.π = (j ≫ q ≫ p ≫ ι) ≫ scalarProjection U ∧
      a = (j ≫ q ≫ p ≫ ι) ≫ chartProjection T ∧
      h ≫ a = pullback.fst D.t a ≫ D.s ∧
      h ≫ ((j ≫ q ≫ p ≫ ι) ≫ scalarProjection U) =
        pullback.snd D.t a ≫ ((j ≫ q ≫ p ≫ ι) ≫ scalarProjection U) ∧
      h ≫ g = pullback.snd D.t a ≫ g

def CoversAlgebraic : Prop :=
  ∀ (Z : Scheme.{0}) (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]
    [AlgebraicGeometry.IsReduced Z],
    Set.Infinite {z : Sp qbar ⟶ Z | z ≫ ι ≫ scalarProjection U = 𝟙 _} →
    (∀ x y, OrbitChart.Rel (D := D) x y → OnNode T ι y → OnNode T ι x) →
    AlgebraicCover T ι

theorem reduced_of_algebraic (hc : CoversAlgebraic T) : CoversReduced T := by
  intro Z ι hι hred hi hsat
  obtain ⟨X,V,N,hV,hN,j,hj,q,hq,het,p,hp,O,hO,hr,W,hs,hpr,hgi,hint,g,hdom,a,h,
    hd,hbig,hbase,ha,ha',hπ,hg⟩ := hc Z ι hi hsat
  obtain ⟨F,hF,Y,hsm,hprop,hgY,hY,e,b,hb,sq,hdy,hby⟩ := descend_target W hd hbig
  refine ⟨F,hF,X,V,N,hV,hN,j,hj,q,hq,het,p,hp,O,hO,hr,Y.X,Y.π,hprop,hsm,hY,hgY,e,
    g ≫ b,inferInstance,a,h,hdy,hby,?_,ha,ha',hπ,?_⟩
  · rw [Category.assoc,sq.w,← Category.assoc,hbase]
  · rw [← Category.assoc,hg,Category.assoc]

#print axioms reduced_of_algebraic
end
end Positive
