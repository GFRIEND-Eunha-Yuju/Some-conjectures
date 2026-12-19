import PositiveEquationVectors
import PositiveGraphValid
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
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
def Outside {r : ℕ} (α : qbar) (q : EqProjective) (p : Poly) (y : Fin r → qbar) : Prop :=
  (∃ i, y i = 1) ∧ (∀ t ∈ q.2, t.eval α (List.ofFn y) = 0) ∧ p.eval α (List.ofFn y) ≠ 0

theorem outside_excludes {r : ℕ} (M : IntermediateField ℚ ℂ) [NumberField M]
    (α : M) (q : EqProjective) (p : Poly)
    (hc : ∀ {F : Type} [Field F] [Algebra M F] (u : Fin r → F),
          (∀ i, u i ∈ Set.range (algebraMap M F)) →
          ∀ i, u i = 1 → (∀ t ∈ q.2, t.eval (algebraMap M F α) (List.ofFn u) = 0) →
          p.eval (algebraMap M F α) (List.ofFn u) = 0) :
    ∀ y : Fin r → qbar, Outside (IntermediateField.inclusion (nf_le_qbar M) α) q p y →
      ¬ ∀ i, (y i : ℂ) ∈ M := by
  letI : Algebra M qbar := (IntermediateField.inclusion (nf_le_qbar M)).toRingHom.toAlgebra
  rintro y ⟨⟨i,hi⟩,hz,hn⟩ hy
  exact hn (hc y (fun j => ⟨⟨(y j : ℂ),hy j⟩,Subtype.ext rfl⟩) i hi hz)

#print axioms outside_excludes
end
end Positive
