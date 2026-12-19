import PositiveDenseAvoid
import PositiveChartPointInverse
import PositiveOpenLift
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
variable {V Z : Scheme.{0}} (π : V ⟶ Sp qbar)
  (f : V ⟶ Z) [Etale f] (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [IsClosedImmersion ι]

def NodeImage (u : Eqns k) : Prop :=
  ∀ y : Sp qbar ⟶ D.U, coordinates T y ∈ points u ↔
    ∃ z : Sp qbar ⟶ Z, z ≫ ι = chartPoint T y

theorem chart_recover (p : V ⟶ Sp (qbar ⊗[ℤ] U)) (hc : p ≫ scalarProjection U = π)
    (z : V.pt qbar) (hz : π.pt z = Sp.pt (RingHom.id qbar)) :
    chartPoint T (z.hom ≫ p ≫ chartProjection T) = z.hom ≫ p := by
  rw [← Category.assoc]
  apply chartPoint_inverse
  rw [Category.assoc,hc]
  exact (congrArg Scheme.pt.hom hz).trans (Sp.map_id)

theorem node_open_lift (u : Eqns k) (hn : NodeImage T ι u)
    (hc : (f ≫ ι) ≫ scalarProjection U = π)
    (W : V.Opens) (hw : ∃ z : V.pt qbar, π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W) :
    ∃ O : Set (Sp (qbar ⊗[ℤ] U)), IsOpen O ∧
      (∃ y, coordinates T y ∈ points u ∧ chartPoint T y default ∈ O) ∧
      ∀ y, coordinates T y ∈ points u → chartPoint T y default ∈ O →
        ∃ z : V.pt qbar, π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W ∧
          z.hom ≫ (f ≫ ι) = chartPoint T y := by
  obtain ⟨O,hO,he⟩ := ι.isClosedEmbedding.isInducing.isOpen_iff.mp (f.isOpenMap _ W.isOpen)
  refine ⟨O,hO,?_,?_⟩
  · obtain ⟨z,hz,hu⟩ := hw
    have hr := chart_recover T π (f ≫ ι) hc z hz
    refine ⟨_,(hn _).mpr ⟨z.hom ≫ f,by rw [hr,Category.assoc]⟩,?_⟩
    rw [hr,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,support_default]
    have hm : f z.support ∈ f '' (W : Set V) := ⟨_,hu,rfl⟩
    rw [← he] at hm
    exact hm
  intro y hy ho
  obtain ⟨a,ha⟩ := (hn y).mp hy
  let t : Z.pt qbar := ⟨a⟩
  have ht : t.support ∈ f '' (W : Set V) := by
    rw [← he,Set.mem_preimage,← support_default]
    rw [← ha,Scheme.Hom.comp_apply] at ho
    exact ho
  obtain ⟨z,hz,hW⟩ := open_lift f t W ht
  have hm : z.hom ≫ f ≫ ι = chartPoint T y := by
    rw [← Category.assoc]
    change (f.pt z).hom ≫ ι = _
    rw [hz]
    exact ha
  refine ⟨z,Scheme.pt.ext ?_,hW,hm⟩
  change z.hom ≫ π = Sp.map (RingHom.id qbar)
  rw [← hc,← Category.assoc,hm,chartPoint_scalar,Sp.map_id]

#print axioms node_open_lift
end
end Positive

