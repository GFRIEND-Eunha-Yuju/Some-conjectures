import PositiveNodeOpen
import PositiveArrowAction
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
variable {V Z X : Scheme.{0}} {M : IntermediateField ℚ ℂ} [NumberField M]
  {ρ : X ⟶ Sp M} (π : V ⟶ Sp qbar) [LocallyOfFiniteType π]
  (f : V ⟶ Z) [Etale f] (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]

theorem arrow_dominates (u : Eqns k) (hn : NodeImage T ι u)
    (hc : (f ≫ ι) ≫ scalarProjection U = π)
    (e : ProjectiveEmbedding ρ) (he : e.n = r) (i : Fin e.n)
    (g : V ⟶ X) (hg : g ≫ ρ = π ≫ Sp.map (IntermediateField.inclusion (nf_le_qbar M)).toRingHom)
    (W : V.Opens) (hW : W = g ⁻¹ᵁ (e.patch i).U) (hd : Dense (g '' (W : Set V)))
    (v : Fin r → V.Raw)
    (hv : ∀ z : V.pt qbar, z.support ∈ W →
      ∀ j, z.eval (v j) = (e.patch i).ev (g.pt z) (Fin.cast he.symm j))
    (a : V ⟶ D.U) (ha : a = (f ≫ ι) ≫ chartProjection T)
    (h : pullback D.t a ⟶ V)
    (ha' : h ≫ a = pullback.fst D.t a ≫ D.s)
    (hπ : h ≫ π = pullback.snd D.t a ≫ π)
    (hg' : h ≫ g = pullback.snd D.t a ≫ g) :
    RawDominates T u (fun x y => ∃ z : V.pt qbar,
      π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W ∧
      (∀ i, z.eval (baseCoords T.l (f ≫ ι) i) = x i) ∧ ∀ j, z.eval (v j) = y j) e he := by
  intro C hC hnC
  obtain ⟨z,hz,hu,hzC⟩ := dense_avoid π g W hd C hC hnC
  let W' : V.Opens := ⟨(W : Set V) ∩ g ⁻¹' Cᶜ,W.isOpen.inter (hC.isOpen_compl.preimage g.continuous)⟩
  obtain ⟨O,hO,hw,hy⟩ := node_open_lift T π f ι u hn hc W' ⟨z,hz,hu,hzC⟩
  refine ⟨O,hO,hw,?_⟩
  intro y hu' hyO
  obtain ⟨t,ht,⟨htW,htC⟩,heq⟩ := hy y hu' hyO
  have hmem : (g.pt t).support ∈ (e.patch i).U := by
    rw [Scheme.pt.support_pt]
    rw [hW] at htW
    exact htW
  refine ⟨g.pt t,i,?_,hmem,by rw [Scheme.pt.support_pt]; exact htC,?_⟩
  · rw [← Scheme.pt.pt_comp,hg,Scheme.pt.pt_comp,ht,Sp.map_pt,Sp.toRingHom_pt]
    rfl
  intro x hr
  have ht' : t.hom ≫ a = y := by rw [ha,← Category.assoc,heq,chartPoint_proj]
  obtain ⟨s,hs,hsπ,hsg⟩ := arrow_action (D := D) a π g h ha' hπ hg' t ht' hr
  have hsW : s.support ∈ W := by
    rw [hW]
    change g s.support ∈ (e.patch i).U
    rw [← Scheme.pt.support_pt,hsg]
    exact hmem
  have hsx := chart_recover T π (f ≫ ι) hc s (hsπ.trans ht)
  rw [← ha,hs] at hsx
  refine ⟨s,hsπ.trans ht,hsW,baseCoords_chartPoint T s _ x hsx.symm,?_⟩
  intro j
  rw [hv s hsW j,hsg]

#print axioms arrow_dominates
end
end Positive
