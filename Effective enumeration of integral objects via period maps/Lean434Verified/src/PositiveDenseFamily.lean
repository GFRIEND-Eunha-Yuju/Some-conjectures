import Mathlib

open AlgebraicGeometry CategoryTheory
namespace Positive
universe u

theorem dense_family {S S' X X' : Scheme.{u}}
    {π : X ⟶ S} {π' : X' ⟶ S'} {b : X' ⟶ X} {f : S' ⟶ S}
    (sq : IsPullback b π' π f) [IsDominant f] [Smooth π] [IrreducibleSpace X'] :
    IrreducibleSpace X := by
  have hr : Set.range b = π ⁻¹' Set.range f := by
    rw [← Scheme.Pullback.range_snd, ← sq.flip.isoPullback_inv_snd]
    change Set.range b = Set.range (b ∘ sq.flip.isoPullback.inv)
    exact (sq.flip.isoPullback.inv.surjective.range_comp b).symm
  have hd : Dense (Set.range b) := by
    rw [hr]
    exact (show Dense (Set.range f) from f.denseRange).preimage π.isOpenMap
  have hi := ((IrreducibleSpace.isIrreducible_univ X').image b b.continuous.continuousOn).closure
  rw [Set.image_univ, hd.closure_eq] at hi
  exact (irreducibleSpace_def X).mpr hi

end Positive
