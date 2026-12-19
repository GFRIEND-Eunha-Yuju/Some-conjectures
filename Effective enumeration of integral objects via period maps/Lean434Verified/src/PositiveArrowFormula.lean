import PositiveNode
import PositiveStartAlg
import ZeroJoinFiber
import OrbitChartBase

open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External

namespace Positive
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2400
set_option backward.isDefEq.respectTransparency false

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  {q : Fin k → MvPolynomial (Fin d) U}
  (x y : Spec (CommRingCat.of qbar) ⟶ D.U)

theorem arrow_solution_iff (z : Fin d → qbar) :
    (∀ j, eval₂ (coord T.u y) z (T.P.relation j) = 0) ↔
      ∃ a : {a : Spec (CommRingCat.of qbar) ⟶ D.R // a ≫ D.t = y},
        coord T.r a.val ∘ T.P.val = z := by
  letI := (coord T.u y).toAlgebra
  have h := start_relations_iff T.P z
  simp only [aeval_map_algebraMap] at h
  constructor
  · intro hz
    obtain ⟨φ, hφ⟩ := h.mp hz
    obtain ⟨a, rfl⟩ := (T.fiberEquiv y).surjective φ
    exact ⟨a, hφ⟩
  · rintro ⟨a, ha⟩
    exact h.mpr ⟨T.fiberEquiv y a, ha⟩

theorem arrow_formula (hq : T.SourceRep q) :
    OrbitChart.Rel (D := D) x y ↔
      ∃ z : Fin d → qbar, (∀ j, eval₂ (coord T.u y) z (T.P.relation j) = 0) ∧
        (fun j => eval₂ (coord T.u y) z (q j)) = coordinates T x := by
  constructor
  · rintro ⟨a, rfl, ht⟩
    refine ⟨coord T.r a ∘ T.P.val, (arrow_solution_iff T y _).mpr ⟨⟨a, ht⟩, rfl⟩, ?_⟩
    funext j
    have h := T.source_value hq a j
    rw [ht] at h
    exact h.symm
  · rintro ⟨z, hz, he⟩
    obtain ⟨a, rfl⟩ := (arrow_solution_iff T y z).mp hz
    refine ⟨a.val, coordinates_injective T ?_, a.property⟩
    refine Eq.trans ?_ he
    funext j
    have h := T.source_value hq a.val j
    rw [a.property] at h
    exact h

theorem forall_arrow_formula (hq : T.SourceRep q) (pred : (Fin k → qbar) → Prop) :
    (∀ x, OrbitChart.Rel (D := D) x y → pred (coordinates T x)) ↔
      ∀ z : Fin d → qbar, (∀ j, eval₂ (coord T.u y) z (T.P.relation j) = 0) →
        pred (fun j => eval₂ (coord T.u y) z (q j)) := by
  constructor
  · intro h z hz
    obtain ⟨a, rfl⟩ := (arrow_solution_iff T y z).mp hz
    have he : (fun j => eval₂ (coord T.u y) (coord T.r a.val ∘ T.P.val) (q j)) =
        coordinates T (a.val ≫ D.s) := by
      funext j
      have e := T.source_value hq a.val j
      rw [a.property] at e
      exact e.symm
    rw [he]
    exact h _ ⟨a.val, rfl, a.property⟩
  · intro h x hx
    obtain ⟨z, hz, he⟩ := (arrow_formula T x y hq).mp hx
    rw [← he]
    exact h z hz

#print axioms arrow_formula
#print axioms forall_arrow_formula

end
end Positive

