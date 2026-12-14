import Q474.Geometry.UnitCharacter
import Q474.Geometry.GraphHyperplane
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary

/-! A Laurent equation gives a projective graph whose hyperplane pulls
back to its actual ideal, including the scheme structure. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {T : Scheme.{0}} {K α : Type} [Field K] [Fintype α]

private theorem graph_cuts_of_coords {β : Type} [Fintype β]
    (π : T ⟶ Sp K) (φ : T ⟶ PSpace β) (c : β → K)
    (t : β → T.Raw) (ht : PSpace.HasCoords φ t)
    {I : T.IdealSheafData}
    (he : ∀ x, I.stalk x = Ideal.span {(∑ i, π.spCoord (c i) * t i) x}) :
    Cuts I (φ.lineMap (PSpace.O1 β)) (graphHyperplane π φ c) := by
  have h : ht.unit.val * graphHyperplane π φ c = ∑ i, π.spCoord (c i) * t i := by
    rw [graphHyperplane, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, ht.unit_mul]
  refine ⟨graphHyperplane_reg π φ c, ?_⟩
  intro x
  rw [he x, ← h, Pi.mul_apply]
  exact Ideal.span_singleton_mul_left_unit (Pi.isUnit_iff.mp ht.unit.isUnit x) _

theorem monomial_graph [IsIntegral T]
    (π : T ⟶ Sp K) (f : α → T.Rawˣ) (hf : ∀ i x, T.RegAt x (f i).val)
    (S : Finset (α → ℤ)) (hS : S.Nonempty) (c : (α → ℤ) → K)
    {I : T.IdealSheafData}
    (he : ∀ x, I.stalk x = Ideal.span
      {(∑ i ∈ S, π.spCoord (c i) * (sectionCharacter f i).val) x}) :
    ∃ φ : T ⟶ PSpace ↥S,
      PSpace.HasCoords φ (fun a => (sectionCharacter f a.val).val) ∧
      (∀ a b : ↥S,
        T.atGen (φ.rawMap (PSpace.X a)) * (∏ l, T.atGen (f l).val ^ b.val l) =
        T.atGen (φ.rawMap (PSpace.X b)) * (∏ l, T.atGen (f l).val ^ a.val l)) ∧
      Cuts I (φ.lineMap (PSpace.O1 ↥S)) (graphHyperplane π φ (fun i => c i.val)) := by
  let t := fun i : ↥S => (sectionCharacter f i.val).val
  have ht : (1 : T.Line).Generates t := by
    refine ⟨fun i x => T.regAt_𝒪.mpr (sectionCharacter_reg f hf i.val x), ?_⟩
    intro x
    obtain ⟨i, hi⟩ := hS
    exact ⟨⟨i, hi⟩, Pi.isUnit_iff.mp (sectionCharacter f i).isUnit x⟩
  refine ⟨ht.hom, ht.hasCoords, ?_, graph_cuts_of_coords π ht.hom _ t ht.hasCoords ?_⟩
  · intro a b
    have hc := congrArg T.atGen ((PSpace.hasCoords_pull_X ht.hom).cross ht.hasCoords a b)
    simp only [map_mul, t, sectionCharacter_value] at hc
    exact hc
  · intro x
    rw [he x]
    have h : (∑ i : ↥S, π.spCoord (c i.val) * t i) =
        ∑ i ∈ S, π.spCoord (c i) * (sectionCharacter f i).val :=
      Finset.sum_attach S (fun i => π.spCoord (c i) * (sectionCharacter f i).val)
    rw [h]

end Q474.Geometry
