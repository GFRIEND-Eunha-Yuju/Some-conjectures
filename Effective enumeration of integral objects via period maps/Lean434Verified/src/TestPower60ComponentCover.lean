import TestPower60Component
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! A finite flat map to a connected locally noetherian base is still
surjective on any nonempty clopen part of its source. In particular, a
smooth source can be replaced by any one of its irreducible components. -/
noncomputable section
namespace Q478.Power60.Component
open AlgebraicGeometry CategoryTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {C Y : Scheme.{0}} {K : Type} [Field K]

/-- Finiteness makes the image closed. Flatness makes it open since a finite
map to a locally noetherian scheme is locally of finite presentation. -/
theorem finite_flat_onto [PreconnectedSpace C] [IsLocallyNoetherian C] [Nonempty Y]
    (p : Y ⟶ C) [IsFinite p] [Flat p] : Surjective p := by
  have hr : IsClopen (Set.range p) := ⟨p.isClosedMap.isClosed_range, p.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (hr.eq_univ (Set.range_nonempty _))⟩

theorem clopen_cover [PreconnectedSpace C] [IsLocallyNoetherian C]
    (p : Y ⟶ C) [IsFinite p] [Flat p] (B : Y.Opens)
    (hB : IsClosed (B : Set Y)) (hne : (B : Set Y).Nonempty) :
    IsClosedImmersion B.ι ∧ IsFinite (B.ι ≫ p) ∧ Flat (B.ι ≫ p) ∧ Surjective (B.ι ≫ p) := by
  have hi : IsClosedImmersion B.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [B.range_ι]; exact hB)
  have : Nonempty B.toScheme := hne.to_subtype
  exact ⟨hi, inferInstance, inferInstance, finite_flat_onto (B.ι ≫ p)⟩

variable [IsIntegral C] (π : C ⟶ Sp K) [LocallyOfFiniteType π]
    (p : Y ⟶ C) [IsFinite p] [Flat p] [Smooth (p ≫ π)]

/-- The component may be prescribed. No surjectivity hypothesis is needed
once the component has been given. -/
theorem component_cover (c : ↥(irreducibleComponents Y)) :
    let B := piece (p ≫ π) c
    IsClopen (B : Set Y) ∧ IsClosedImmersion B.ι ∧ IsIntegral B.toScheme ∧
      IsFinite (B.ι ≫ p) ∧ Flat (B.ι ≫ p) ∧ Surjective (B.ι ≫ p) ∧ Smooth ((B.ι ≫ p) ≫ π) := by
  let B := piece (p ≫ π) c
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨cl, hi, hI⟩ := piece_spec (p ≫ π) c
  obtain ⟨_, hf, hflat, hs⟩ := clopen_cover p B cl.isClosed c.property.1.nonempty
  exact ⟨cl, hi, hI, hf, hflat, hs, by rw [Category.assoc]; infer_instance⟩

/-- Choose an integral subcover of a given smooth finite flat cover. -/
theorem exists_component_cover [Surjective p] :
    ∃ B : Y.Opens, (B : Set Y) ∈ irreducibleComponents Y ∧ IsClopen (B : Set Y) ∧
      IsClosedImmersion B.ι ∧ IsIntegral B.toScheme ∧ IsFinite (B.ι ≫ p) ∧
      Flat (B.ι ≫ p) ∧ Surjective (B.ι ≫ p) ∧ Smooth ((B.ι ≫ p) ≫ π) := by
  obtain ⟨y, _⟩ := p.surjective (genericPoint C)
  let c : ↥(irreducibleComponents Y) := ⟨_, irreducibleComponent_mem_irreducibleComponents y⟩
  exact ⟨piece (p ≫ π) c, c.property, component_cover π p c⟩

#check component_cover
#check exists_component_cover
#print axioms finite_flat_onto
#print axioms clopen_cover
#print axioms component_cover
#print axioms exists_component_cover
end Q478.Power60.Component
