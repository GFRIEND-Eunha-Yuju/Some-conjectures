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
def SingleTargetNode (u : Eqns k) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) 
    (X V N Z : Scheme.{0}) (_ : TopologicalSpace.NoetherianSpace X) (_ : IsAffine V) (_ : IsAffine N)
    (π : X ⟶ Sp qbar) (_ : LocallyOfFiniteType π)
    (j : X ⟶ V) (_ : IsOpenImmersion j)
    (i₀ : V ⟶ Sp (qbar ⊗[ℤ] U)) (_ : IsFinite i₀)
    (q : V ⟶ N) (_ : IsFinite q) (_ : Etale q)
    (p : N ⟶ Z) (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) (_ : IsClosedImmersion ι)
    (O : Z.Opens) (_ : IsIso (p ∣_ O)),
    i₀ = q ≫ p ≫ ι ∧ Set.range (j ≫ q ≫ p) ⊆ (O : Set Z) ∧
    (j ≫ i₀) ≫ Sp.map
      (Algebra.TensorProduct.includeLeft : qbar →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom = π ∧
    NodeImage T ι u ∧
    ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp F) (_ : IsProper ρ) (_ : Smooth ρ) (_ : IsIntegral Y)
      (_ : GeometricallyIrreducible ρ) (e : ProjectiveEmbedding ρ)
      (g : X ⟶ Y) (_ : IsDominant g) (a : X ⟶ D.U) (h : pullback D.t a ⟶ X),
      0 < topologicalKrullDim Y ∧ HasSection ρ ∧
      g ≫ ρ = π ≫ Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom ∧
      a = (j ≫ i₀) ≫ chartProjection T ∧
      h ≫ a = pullback.fst D.t a ≫ D.s ∧
      h ≫ π = pullback.snd D.t a ≫ π ∧ h ≫ g = pullback.snd D.t a ≫ g

theorem equivariant_of_single {u : Eqns k} (h : SingleTargetNode T u) :
    EquivariantNode T u := by
  obtain ⟨F,hF,X,V,N,Z,hX,hV,hN,π,hπ,j,hj,i₀,hfin,q,hq,het,p,ι,hι,
    O,hO,hfac,hr,hc,hn,Y,ρ,hp,hs,hy,hg,e,g,hdom,a,h,hd,hsec,hbase,ha,ha',hπ',hg'⟩ := h
  obtain ⟨i,hi⟩ := dense_patch g e
  let W := g ⁻¹ᵁ (e.patch i).U
  refine ⟨F,hF,e.n,X,V,N,Z,hV,hN,π,hπ,W,(TopologicalSpace.noetherianSpace_iff_opens X).mp hX W,
    densePatchCoords g e i,densePatchCoords_reg g e i,j,hj,i₀,hfin,q,hq,het,p,ι,hι,
    O,hO,hfac,hr,hc,hn,?_⟩
  intro M hM hFM
  let σ := (IntermediateField.inclusion hFM).toRingHom
  let b := pullback.fst ρ (Sp.map σ)
  let ρ' := pullback.snd ρ (Sp.map σ)
  have sq : IsPullback b ρ' ρ (Sp.map σ) := IsPullback.of_hasPullback _ _
  obtain ⟨hp',hs',hgM,hy',hd',hsec'⟩ := target_base sq hd hsec
  haveI : IsFinite b := MorphismProperty.of_isPullback sq.flip (finite_base hFM)
  obtain ⟨g',hgb,hgρ⟩ := lift_base hbase hFM sq
  refine ⟨_,ρ',hp',hs',hy',hgM,embeddingBase sq e,rfl,i,g',a,h,hd',hsec',hgρ,?_,?_,?_,
    ha,ha',hπ',?_⟩
  · rw [embeddingBase_patch, ← Scheme.Hom.comp_preimage, hgb]
  · apply dense_of_finite_image b
    rw [← Set.image_comp]
    change Dense ((g' ≫ b) '' (W : Set X))
    rw [hgb]
    exact hi
  · intro z _ l
    rw [embeddingBase_ev, densePatchCoords_eval, ← Scheme.pt.pt_comp, hgb]
    rfl
  · apply sq.hom_ext
    · simp only [Category.assoc, hgb, hg']
    · rw [Category.assoc, Category.assoc, hgρ, ← Category.assoc h π, hπ', Category.assoc]

#print axioms equivariant_of_single
end
end Positive
