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
def RawDominates (u : Eqns k) (R : (Fin k → qbar) → (Fin r → qbar) → Prop)
    {M : IntermediateField ℚ ℂ} [NumberField M] {X : Scheme.{0}} {π : X ⟶ Sp M}
    (e : ProjectiveEmbedding π) (he : e.n = r) : Prop :=
  ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
    ∃ O : Set (Spec (CommRingCat.of (qbar ⊗[ℤ] U))), IsOpen O ∧
      (∃ y, coordinates T y ∈ points u ∧ chartPoint T y default ∈ O) ∧
      ∀ y, coordinates T y ∈ points u → chartPoint T y default ∈ O →
        ∃ (x : X.pt qbar) (i : Fin e.n),
          π.pt x = Sp.pt (IntermediateField.inclusion (nf_le_qbar M)).toRingHom ∧
          x.support ∈ (e.patch i).U ∧ x.support ∉ Z ∧
          ∀ a, OrbitChart.Rel (D := D) a y →
            R (coordinates T a) (fun j => (e.patch i).ev x (Fin.cast he.symm j))

def RawTargets (F : IntermediateField ℚ ℂ) (u : Eqns k)
    (R : (Fin k → qbar) → (Fin r → qbar) → Prop) : Prop :=
  ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
    ∃ (X : Scheme.{0}) (π : X ⟶ Sp M) (_ : IsProper π) (_ : Smooth π) (_ : IsIntegral X)
      (_ : GeometricallyIrreducible π) (e : ProjectiveEmbedding π) (he : e.n = r),
      0 < topologicalKrullDim X ∧ HasSection π ∧ RawDominates T u R e he

theorem targets_of_raw {F : IntermediateField ℚ ℂ} {u : Eqns k}
    {R : (Fin k → qbar) → (Fin r → qbar) → Prop}
    (P : Projected qbar (Fin k ⊕ Fin r))
    (hp : ∀ x y, P.Holds (RingHom.id qbar) (Sum.elim x y) ↔ R x y)
    (h : RawTargets T F u R) : DominantTargets T F u P := by
  intro M hM hFM
  obtain ⟨X,π,hp',hs,hi,hg,e,he,hd,hsec,hdom⟩ := h M hFM
  refine ⟨X,π,hp',hs,hi,hg,e,he,hd,hsec,?_⟩
  intro Z hZ hn
  obtain ⟨O,hO,hw,hy⟩ := hdom Z hZ hn
  refine ⟨O,hO,hw,?_⟩
  intro y hu hyO
  obtain ⟨x,i,hx,hU,hz,hv⟩ := hy y hu hyO
  exact ⟨x,i,hx,hU,hz,fun a ha => (hp _ _).mpr (hv a ha)⟩

#print axioms targets_of_raw
end
end Positive

