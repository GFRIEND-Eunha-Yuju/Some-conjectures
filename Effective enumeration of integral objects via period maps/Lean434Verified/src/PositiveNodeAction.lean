import PositiveComplexCover
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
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
theorem node_action (Z : SchFT qbar) (ι : Z.X ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]
    [AlgebraicGeometry.IsReduced Z.X] (hc : ι ≫ scalarProjection U = Z.π)
    (hs : ∀ x y, OrbitChart.Rel (D := D) x y → OnNode T ι y → OnNode T ι x) :
    HasAction D (ι ≫ chartProjection T) Z.π := by
  let a := ι ≫ chartProjection T
  let P := pullback D.t a
  let r := pullback.fst D.t a
  let s := pullback.snd D.t a
  let π := s ≫ Z.π
  have : AlgebraicGeometry.IsReduced P := Smooth.isReduced s
  have sq := Sp.pb_tensor ℤ qbar U
  have eq : π ≫ Sp.map (algebraMap ℤ qbar) =
      (r ≫ D.s ≫ T.u.hom) ≫ Sp.map (algebraMap ℤ U) :=
    AlgebraicGeometry.specZIsTerminal.hom_ext _ _
  let f := sq.lift π (r ≫ D.s ≫ T.u.hom) eq
  have hf : f ≫ scalarProjection U = π := sq.lift_fst ..
  have hg : f ≫ chartProjection T = r ≫ D.s := by
    unfold chartProjection
    rw [← Category.assoc]
    have hfr : f ≫ Sp.map (Algebra.TensorProduct.includeRight :
        U →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom = r ≫ D.s ≫ T.u.hom := sq.lift_snd ..
    unfold Sp.map at hfr
    rw [hfr,Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hr : Set.range f ⊆ Set.range ι := by
    by_contra hn
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := Set.not_subset.mp hn
    obtain ⟨⟨z,hz⟩,hm⟩ := π.exists_geom_of_locallyClosed (K := qbar) ⟨𝟙 _⟩
      (show (f ⁻¹' (Set.range ι)ᶜ).Nonempty from ⟨x,hx⟩)
      (ι.isClosedEmbedding.isClosed_range.isOpen_compl.preimage f.continuous).isLocallyClosed
    have hz' : z.hom ≫ π = 𝟙 _ := congrArg Scheme.pt.hom hz
    have hy : OnNode T ι (z.hom ≫ s ≫ a) := by
      refine ⟨z.hom ≫ s,?_⟩
      have he := chartPoint_inverse T ((z.hom ≫ s) ≫ ι)
        (by rw [Category.assoc,hc,Category.assoc]; exact hz')
      simpa only [Category.assoc,a] using he.symm
    have rel : OrbitChart.Rel (D := D) (z.hom ≫ r ≫ D.s) (z.hom ≫ s ≫ a) :=
      ⟨z.hom ≫ r,Category.assoc ..,by rw [Category.assoc,pullback.condition]⟩
    obtain ⟨v,hv⟩ := hs _ _ rel hy
    have he := chartPoint_inverse T (z.hom ≫ f) (by rw [Category.assoc,hf,hz'])
    rw [Category.assoc,hg] at he
    apply hm
    refine ⟨v default,?_⟩
    rw [← support_default z]
    exact congrArg (fun l => l default) (hv.trans he)
  obtain ⟨h,he⟩ := IsClosedImmersion.exists_lift_of_reduced f ι hr
  refine ⟨h,?_,?_⟩
  · rw [← hc,← Category.assoc,he,hf,hc]
  · rw [← Category.assoc,he,hg]

#print axioms node_action
end
end Positive
