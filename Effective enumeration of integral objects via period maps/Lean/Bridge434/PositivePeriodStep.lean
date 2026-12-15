import PositiveComplexCover
import PositiveInfiniteDimension
import PositiveReducedComplex
import PositiveNodeAction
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
def PeriodStep (D : Atlas (placeOpen K s).toScheme) : Prop :=
  ∀ (Z : SchFT qbar) (a : Z.X ⟶ D.U),
    let u := Sp.map (algebraMap qbar ℂ)
    let W := Z.baseChange u
    AlgebraicGeometry.IsReduced W.X →
    0 < topologicalKrullDim W.X →
    HasAction D ((Z.cart u).hom ≫ a) W.π →
    IsClosedImmersion (prod.lift W.π ((Z.cart u).hom ≫ a)) →
    ComplexNode (D := D) Z a

theorem complex_action (Z : SchFT qbar) (a : Z.X ⟶ D.U) (ha : HasAction D a Z.π) :
    let u := Sp.map (algebraMap qbar ℂ)
    HasAction D ((Z.cart u).hom ≫ a) (Z.baseChange u).π := by
  let u := Sp.map (algebraMap qbar ℂ)
  have sy : IsPullback u (𝟙 (Sp ℂ)) (𝟙 (Sp qbar)) u := .of_vert_isIso ⟨by simp⟩
  obtain ⟨h,hg,h₁⟩ := ha
  obtain ⟨h',h₂,h₃,_⟩ := action_fiber (Z.cart u).pb sy a Z.π h h₁ hg hg
    (Z.baseChange u).π (Z.cart u).pb.w.symm (Category.comp_id _)
  exact ⟨h',h₃,h₂⟩

theorem chart_product_closed (Z : SchFT qbar) (ι : Z.X ⟶ Sp (qbar ⊗[ℤ] U))
    [IsClosedImmersion ι] (hc : ι ≫ scalarProjection U = Z.π) :
    IsClosedImmersion (prod.lift Z.π (ι ≫ chartProjection T)) := by
  let f := Sp.map (algebraMap ℤ qbar)
  let g := Sp.map (algebraMap ℤ U)
  have sq : IsPullback prod.fst prod.snd f g := by
    refine .mk' (AlgebraicGeometry.specZIsTerminal.hom_ext ..) (fun _ _ _ => prod.hom_ext) ?_
    exact fun _ a b _ => ⟨prod.lift a b,prod.lift_fst ..,prod.lift_snd ..⟩
  let e := (Sp.pb_tensor ℤ qbar U).isoPullback ≪≫ sq.isoPullback.symm
  have he : ι ≫ e.hom ≫ prod.map (𝟙 (Sp qbar)) T.u.inv =
      prod.lift Z.π (ι ≫ chartProjection T) := by
    apply prod.hom_ext
    · simp only [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
      unfold e
      rw [Iso.trans_hom,Category.assoc,Iso.symm_hom,sq.isoPullback_inv_fst,
        (Sp.pb_tensor ℤ qbar U).isoPullback_hom_fst]
      exact hc
    · simp only [Category.assoc,prod.map_snd,prod.lift_snd]
      unfold e
      rw [Iso.trans_hom,Category.assoc,Iso.symm_hom,
        ← Category.assoc sq.isoPullback.inv,sq.isoPullback_inv_snd,
        ← Category.assoc (Sp.pb_tensor ℤ qbar U).isoPullback.hom,
        (Sp.pb_tensor ℤ qbar U).isoPullback_hom_snd]
      rfl
  rw [← he]
  infer_instance

theorem complex_of_period (h : PeriodStep D) : CoversComplex T := by
  intro Z ι hι hred hc hi hs
  let u := Sp.map (algebraMap qbar ℂ)
  have hu : Surjective (Z.cart u).hom := MorphismProperty.of_isPullback
    (Z.cart u).pb.flip (by unfold u; infer_instance)
  exact h Z (ι ≫ chartProjection T) (reduced_complex Z)
    (infinite_dimension_complex Z hi (Z.baseChange u) (Z.cart u).hom)
    (complex_action (D := D) Z _ (node_action T Z ι hc hs))
    (MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (isPullback_prodLift_of_isPullback (Z.cart u).pb _) (chart_product_closed T Z ι hc))

#print axioms complex_of_period
end
end Positive
