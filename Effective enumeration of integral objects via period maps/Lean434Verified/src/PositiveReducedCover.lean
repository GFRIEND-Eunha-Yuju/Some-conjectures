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
def OnNode {Z : Scheme.{0}} (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) (y : Sp qbar ⟶ D.U) : Prop :=
  ∃ z : Sp qbar ⟶ Z, z ≫ ι = chartPoint T y

def GeometricCover {Z : Scheme.{0}} (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
    (X V N : Scheme.{0}) (_ : IsAffine V) (_ : IsAffine N)
    (j : X ⟶ V) (_ : IsOpenImmersion j)
    (q : V ⟶ N) (_ : IsFinite q) (_ : Etale q)
    (p : N ⟶ Z) (_ : IsFinite p) (O : Z.Opens) (_ : IsIso (p ∣_ O)),
    Set.range (j ≫ q ≫ p) ⊆ (O : Set Z) ∧
    ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp F) (_ : IsProper ρ) (_ : Smooth ρ) (_ : IsIntegral Y)
      (_ : GeometricallyIrreducible ρ) (_ : ProjectiveEmbedding ρ)
      (g : X ⟶ Y) (_ : IsDominant g) (a : X ⟶ D.U) (h : pullback D.t a ⟶ X),
      0 < topologicalKrullDim Y ∧ Big (canonical ρ) ∧
      g ≫ ρ = ((j ≫ q ≫ p ≫ ι) ≫ scalarProjection U) ≫
        Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom ∧
      a = (j ≫ q ≫ p ≫ ι) ≫ chartProjection T ∧
      h ≫ a = pullback.fst D.t a ≫ D.s ∧
      h ≫ ((j ≫ q ≫ p ≫ ι) ≫ scalarProjection U) =
        pullback.snd D.t a ≫ ((j ≫ q ≫ p ≫ ι) ≫ scalarProjection U) ∧
      h ≫ g = pullback.snd D.t a ≫ g

def CoversReduced : Prop :=
  ∀ (Z : Scheme.{0}) (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]
    [AlgebraicGeometry.IsReduced Z],
    Set.Infinite {z : Sp qbar ⟶ Z | z ≫ ι ≫ scalarProjection U = 𝟙 _} →
    (∀ x y, OrbitChart.Rel (D := D) x y → OnNode T ι y → OnNode T ι x) →
    GeometricCover T ι

theorem single_of_reduced [Algebra (𝓞 K) U] {m : ℕ}
    (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin m))
    (cover : CoversReduced T) {u : Eqns k} (hu : Valid T b u) (hs : Saturated T u)
    (hi : (points u).Infinite) : SingleTargetNode T u := by
  obtain ⟨Z,ι,hι,hred,hn⟩ := node_scheme T u
  have sat : ∀ x y, OrbitChart.Rel (D := D) x y → OnNode T ι y → OnNode T ι x :=
    fun x y hxy hy => (hn x).mp (hs x y hxy ((hn y).mpr hy))
  obtain ⟨F,hF,X,V,N,hV,hN,j,hj,q,hq,het,p,hp,O,hO,hr,Y,ρ,hy,hs',hi',hg,e,g,
    hd,a,h,hdim,hbig,hbase,ha,ha',hπ,hg'⟩ :=
    cover Z ι (node_infinite T b ι hu hi hn) sat
  have := tensor_noetherian Q
  have := tensor_finite Q
  have hft : LocallyOfFiniteType (scalarProjection U) := by
    unfold scalarProjection
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr (tensor_finite Q)
  refine ⟨F,hF,X,V,N,Z,noetherian_of_open_finite j (q ≫ p ≫ ι),hV,hN,
    (j ≫ q ≫ p ≫ ι) ≫ scalarProjection U,inferInstance,j,hj,q ≫ p ≫ ι,inferInstance,
    q,hq,het,p,ι,hι,O,hO,rfl,hr,rfl,hn,Y,ρ,hy,hs',hi',hg,e,g,hd,a,h,hdim,
    hasSection_of_big e hbig,hbase,ha,ha',hπ,hg'⟩

#print axioms single_of_reduced
end
end Positive
