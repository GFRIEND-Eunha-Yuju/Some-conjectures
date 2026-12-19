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
def EquivariantNode (u : Eqns k) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (r : ℕ)
    (X V N Z : Scheme.{0}) (_ : IsAffine V) (_ : IsAffine N)
    (π : X ⟶ Sp qbar) (_ : LocallyOfFiniteType π)
    (W : X.Opens) (_ : IsCompact (W : Set X))
    (v : Fin r → X.Raw) (_ : ∀ i, X.RegOn W (v i))
    (j : X ⟶ V) (_ : IsOpenImmersion j)
    (i₀ : V ⟶ Sp (qbar ⊗[ℤ] U)) (_ : IsFinite i₀)
    (q : V ⟶ N) (_ : IsFinite q) (_ : Etale q)
    (p : N ⟶ Z) (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) (_ : IsClosedImmersion ι)
    (O : Z.Opens) (_ : IsIso (p ∣_ O)),
    i₀ = q ≫ p ≫ ι ∧ Set.range (j ≫ q ≫ p) ⊆ (O : Set Z) ∧
    (j ≫ i₀) ≫ Sp.map
      (Algebra.TensorProduct.includeLeft : qbar →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom = π ∧
    NodeImage T ι u ∧
    ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
      ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp M) (_ : IsProper ρ) (_ : Smooth ρ) (_ : IsIntegral Y)
        (_ : GeometricallyIrreducible ρ) (e : ProjectiveEmbedding ρ) (he : e.n = r)
        (i : Fin e.n) (g : X ⟶ Y) (a : X ⟶ D.U) (h : pullback D.t a ⟶ X),
        0 < topologicalKrullDim Y ∧ HasSection ρ ∧
        g ≫ ρ = π ≫ Sp.map (IntermediateField.inclusion (nf_le_qbar M)).toRingHom ∧
        W = g ⁻¹ᵁ (e.patch i).U ∧ Dense (g '' (W : Set X)) ∧
        (∀ z : X.pt qbar, z.support ∈ W →
          ∀ j, z.eval (v j) = (e.patch i).ev (g.pt z) (Fin.cast he.symm j)) ∧
        a = (j ≫ i₀) ≫ chartProjection T ∧
        h ≫ a = pullback.fst D.t a ≫ D.s ∧
        h ≫ π = pullback.snd D.t a ≫ π ∧ h ≫ g = pullback.snd D.t a ≫ g

theorem normalized_of_equivariant {u : Eqns k} (h : EquivariantNode T u) :
    NormalizedNode T u := by
  obtain ⟨F,hF,r,X,V,N,Z,hV,hN,π,hπ,W,hw,v,hv,j,hj,i₀,hfin,q,hq,het,p,ι,hι,
    O,hO,hfac,hr,hc,hn,ht⟩ := h
  haveI : Etale (j ≫ q ≫ p) := (normalization_locus j q p O hr).1
  have hcomp : (j ≫ q ≫ p) ≫ ι = j ≫ i₀ := by rw [hfac]; simp only [Category.assoc]
  refine ⟨F,hF,r,X,V,N,Z,hV,hN,π,hπ,W,hw,v,hv,j,hj,i₀,hfin,q,hq,het,p,ι,inferInstance,
    O,hO,hfac,hr,hc,?_,?_⟩
  · obtain ⟨Y,ρ,_,_,hy,_,e,_,i,g,_,_,_,_,_,_,hd,_⟩ := ht F le_rfl
    obtain ⟨z,hz,hu,_⟩ := dense_avoid π g W hd ∅ isClosed_empty Set.empty_ne_univ
    exact ⟨z,hz,hu⟩
  intro M hM hFM
  obtain ⟨Y,ρ,hp,hs,hy,hg,e,he,i,g,a,h,hd,hsec,hbase,hW,hdense,hev,ha,ha',hπ',hg'⟩ := ht M hFM
  refine ⟨Y,ρ,hp,hs,hy,hg,e,he,hd,hsec,?_⟩
  have hj' : ((j ≫ q ≫ p) ≫ ι) ≫ scalarProjection U = π := by rw [hcomp]; exact hc
  have ha'' : a = ((j ≫ q ≫ p) ≫ ι) ≫ chartProjection T := by rw [hcomp,ha]
  have hres := arrow_dominates T π (j ≫ q ≫ p) ι u hn hj' e he i g hbase W hW hdense
    v hev a ha'' h ha' hπ' hg'
  rw [hcomp] at hres
  exact hres

#print axioms normalized_of_equivariant
end
end Positive

